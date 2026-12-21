import csv
import hashlib
import hmac
import io
import math
import os
import re
import sqlite3
import time
from datetime import datetime, timedelta, timezone
from functools import wraps

from flask import Flask, Response, jsonify, redirect, render_template, request, session, url_for
from werkzeug.security import check_password_hash, generate_password_hash

IST = timezone(timedelta(hours=5, minutes=30))


def now_ist_str():
    return datetime.now(IST).strftime("%Y-%m-%d %H:%M:%S")


app = Flask(__name__)

# Secret key for Flask sessions (override with FLASK_SECRET_KEY in production)
app.secret_key = os.environ.get("FLASK_SECRET_KEY") or os.urandom(32)
app.config.update(
    SESSION_COOKIE_HTTPONLY=True,
    SESSION_COOKIE_SAMESITE="Lax",
    SESSION_COOKIE_SECURE=os.environ.get("COOKIE_SECURE", "0") == "1",
)

# Secret key shared for generating time-based QR tokens (override in production)
QR_SECRET_KEY = os.environ.get("QR_SECRET_KEY", "CSE_5TH_SEM_SUPER_SECRET_KEY_2026").encode("utf-8")
SLOT_SECONDS = 10      # QR & 2-digit PIN refresh every 10 seconds
GRACE_SLOTS = 2        # Allows current + 1 previous slot (~20s total) for slow networks
DB_NAME = os.environ.get("DB_NAME", "attendance.db")
BACKUP_DIR = os.environ.get("BACKUP_DIR", "backups")

# Geofence configuration (mobile-data friendly; enable with REQUIRE_GEOFENCE=1)
REQUIRE_GEOFENCE = os.environ.get("REQUIRE_GEOFENCE", "0") == "1"
CLASSROOM_LAT = float(os.environ.get("CLASSROOM_LAT", "12.9716"))
CLASSROOM_LNG = float(os.environ.get("CLASSROOM_LNG", "77.5946"))
GEOFENCE_RADIUS_M = float(os.environ.get("GEOFENCE_RADIUS_M", "35.0"))
MAX_GPS_ACCURACY_M = float(os.environ.get("MAX_GPS_ACCURACY_M", "40.0"))

# Burst detection thresholds
BURST_WINDOW_SECONDS = int(os.environ.get("BURST_WINDOW_SECONDS", "30"))
BURST_THRESHOLD = int(os.environ.get("BURST_THRESHOLD", "8"))

SUBJECTS = [
    {"code": "22CS51", "name": "SEPM"},
    {"code": "22CS52", "name": "CN"},
    {"code": "22CS53", "name": "AI"},
    {"code": "22CS553", "name": "NoSQL"},
    {"code": "22CS577", "name": "Aptitude"},
    {"code": "22CS58", "name": "ENV"},
]
VALID_SUBJECT_CODES = {s["code"] for s in SUBJECTS}
SUBJECT_NAME_MAP = {s["code"]: s["name"] for s in SUBJECTS}
DEFAULT_SUBJECT = "22CS51"


def normalize_subject(raw_subject):
    code = (raw_subject or DEFAULT_SUBJECT).strip().upper()
    return code if code in VALID_SUBJECT_CODES else DEFAULT_SUBJECT


def escape_like(value):
    return value.replace("\\", "\\\\").replace("%", "\\%").replace("_", "\\_")


USN_PATTERN = re.compile(r"^3BR\d{2}CS\d{3}$")


def is_valid_usn(usn):
    return bool(USN_PATTERN.match((usn or "").strip().upper()))


def get_db_connection():
    conn = sqlite3.connect(DB_NAME)
    conn.row_factory = sqlite3.Row
    return conn


def get_client_ip():
    cf_ip = request.headers.get("CF-Connecting-IP")
    if cf_ip:
        return cf_ip.strip()
    xff = request.headers.get("X-Forwarded-For")
    if xff:
        return xff.split(",")[0].strip()
    return request.remote_addr or "unknown"


def haversine_meters(lat1, lon1, lat2, lon2):
    r = 6371000.0
    phi1, phi2 = math.radians(lat1), math.radians(lat2)
    dphi = math.radians(lat2 - lat1)
    dlambda = math.radians(lon2 - lon1)
    a = math.sin(dphi / 2) ** 2 + math.cos(phi1) * math.cos(phi2) * math.sin(dlambda / 2) ** 2
    return 2 * r * math.atan2(math.sqrt(a), math.sqrt(1 - a))


def log_security_event(event_type, roll_no=None, subject_code=None, detail="", severity="warn"):
    ip = get_client_ip()
    now_ts = int(time.time())
    now_str = now_ist_str()
    conn = get_db_connection()
    cursor = conn.cursor()
    cursor.execute(
        """
        INSERT INTO security_events (event_type, severity, roll_no, subject_code, ip_address, detail, created_at)
        VALUES (?, ?, ?, ?, ?, ?, ?)
        """,
        (event_type, severity, roll_no, subject_code, ip, detail, now_str),
    )

    cutoff_str = datetime.fromtimestamp(now_ts - BURST_WINDOW_SECONDS, tz=IST).strftime("%Y-%m-%d %H:%M:%S")
    cursor.execute(
        "SELECT COUNT(*) AS cnt FROM security_events WHERE ip_address = ? AND created_at >= ?",
        (ip, cutoff_str),
    )
    recent_cnt = cursor.fetchone()["cnt"]
    if recent_cnt >= BURST_THRESHOLD and event_type != "burst_detected":
        cursor.execute(
            """
            INSERT INTO security_events (event_type, severity, roll_no, subject_code, ip_address, detail, created_at)
            VALUES (?, ?, ?, ?, ?, ?, ?)
            """,
            (
                "burst_detected",
                "high",
                roll_no,
                subject_code,
                ip,
                f"{recent_cnt} events within {BURST_WINDOW_SECONDS}s",
                now_str,
            ),
        )

    conn.commit()
    conn.close()


def snapshot_db_if_needed():
    """Creates one daily backup copy of attendance.db in BACKUP_DIR."""
    if not os.path.exists(DB_NAME):
        return
    os.makedirs(BACKUP_DIR, exist_ok=True)
    today_tag = datetime.now(IST).strftime("%Y-%m-%d")
    dest = os.path.join(BACKUP_DIR, f"attendance_{today_tag}.db")
    if os.path.exists(dest):
        return
    src_conn = sqlite3.connect(DB_NAME)
    dst_conn = sqlite3.connect(dest)
    with dst_conn:
        src_conn.backup(dst_conn)
    dst_conn.close()
    src_conn.close()


def seed_default_users(cursor):
    """Seeds admin + 6 subject-scoped faculty accounts only when users table is empty."""
    cursor.execute("SELECT COUNT(*) AS cnt FROM users")
    if cursor.fetchone()["cnt"] > 0:
        return

    now_str = now_ist_str()
    admin_user = os.environ.get("ADMIN_USERNAME", "admin").strip().lower()
    admin_pass = os.environ.get("ADMIN_PASSWORD", "admin@CS")

    users_to_seed = [
        (admin_user, generate_password_hash(admin_pass), "admin", None, now_str),
    ]

    for subj in SUBJECTS:
        code = subj["code"]
        env_key = f"FACULTY_{code}_PASSWORD"
        faculty_pass = os.environ.get(env_key, f"@{code.lower()}")
        username = f"faculty_{code.lower()}"
        users_to_seed.append(
            (username, generate_password_hash(faculty_pass), "faculty", code, now_str)
        )

    cursor.executemany(
        """
        INSERT OR IGNORE INTO users (username, password_hash, role, subject_code, created_at)
        VALUES (?, ?, ?, ?, ?)
        """,
        users_to_seed,
    )


def init_db():
    db_parent = os.path.dirname(DB_NAME)
    if db_parent:
        os.makedirs(db_parent, exist_ok=True)
    conn = get_db_connection()
    cursor = conn.cursor()

    cursor.execute("""
        CREATE TABLE IF NOT EXISTS users (
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            username TEXT UNIQUE NOT NULL,
            password_hash TEXT NOT NULL,
            role TEXT NOT NULL CHECK(role IN ('admin', 'faculty')),
            subject_code TEXT,
            created_at TEXT NOT NULL
        )
    """)

    cursor.execute("""
        CREATE TABLE IF NOT EXISTS students (
            roll_no TEXT PRIMARY KEY,
            name TEXT NOT NULL,
            credential_id TEXT NOT NULL UNIQUE,
            device_id TEXT,
            registered_at TEXT,
            is_active INTEGER NOT NULL DEFAULT 1,
            deactivated_at TEXT,
            deactivated_by TEXT
        )
    """)

    cursor.execute("PRAGMA table_info(students)")
    student_cols = {col["name"] for col in cursor.fetchall()}
    if "device_id" not in student_cols:
        cursor.execute("ALTER TABLE students ADD COLUMN device_id TEXT")
    if "registered_at" not in student_cols:
        cursor.execute("ALTER TABLE students ADD COLUMN registered_at TEXT")
    if "is_active" not in student_cols:
        cursor.execute("ALTER TABLE students ADD COLUMN is_active INTEGER NOT NULL DEFAULT 1")
    if "deactivated_at" not in student_cols:
        cursor.execute("ALTER TABLE students ADD COLUMN deactivated_at TEXT")
    if "deactivated_by" not in student_cols:
        cursor.execute("ALTER TABLE students ADD COLUMN deactivated_by TEXT")

    cursor.execute("""
        CREATE TABLE IF NOT EXISTS attendance (
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            roll_no TEXT NOT NULL,
            name TEXT NOT NULL,
            subject_code TEXT NOT NULL,
            subject_name TEXT NOT NULL,
            date TEXT NOT NULL,
            time TEXT NOT NULL,
            UNIQUE(roll_no, subject_code, date)
        )
    """)

    cursor.execute("PRAGMA table_info(attendance)")
    att_cols = {col["name"] for col in cursor.fetchall()}
    if "subject_code" not in att_cols and "subject" in att_cols:
        cursor.execute("ALTER TABLE attendance ADD COLUMN subject_code TEXT")
        cursor.execute("ALTER TABLE attendance ADD COLUMN subject_name TEXT")
        cursor.execute("UPDATE attendance SET subject_code = subject WHERE subject_code IS NULL")

    cursor.execute("""
        UPDATE attendance
        SET subject_name = CASE subject_code
            WHEN '22CS51' THEN 'SEPM'
            WHEN '22CS52' THEN 'CN'
            WHEN '22CS53' THEN 'AI'
            WHEN '22CS553' THEN 'NoSQL'
            WHEN '22CS577' THEN 'Aptitude'
            WHEN '22CS58' THEN 'ENV'
            ELSE COALESCE(subject_name, subject_code)
        END
        WHERE subject_name IS NULL OR subject_name = ''
    """)

    cursor.execute("""
        CREATE TABLE IF NOT EXISTS enrollments (
            roll_no TEXT NOT NULL,
            subject_code TEXT NOT NULL,
            PRIMARY KEY (roll_no, subject_code)
        )
    """)

    cursor.execute("""
        CREATE TABLE IF NOT EXISTS session_freezes (
            subject_code TEXT NOT NULL,
            date TEXT NOT NULL,
            frozen INTEGER NOT NULL DEFAULT 1,
            updated_by TEXT,
            updated_at TEXT NOT NULL,
            PRIMARY KEY (subject_code, date)
        )
    """)

    cursor.execute("""
        CREATE TABLE IF NOT EXISTS security_events (
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            event_type TEXT NOT NULL,
            severity TEXT NOT NULL DEFAULT 'warn',
            roll_no TEXT,
            subject_code TEXT,
            ip_address TEXT,
            detail TEXT,
            created_at TEXT NOT NULL
        )
    """)

    cursor.execute("""
        CREATE TABLE IF NOT EXISTS device_change_requests (
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            roll_no TEXT NOT NULL,
            reason TEXT NOT NULL,
            new_device_id TEXT,
            status TEXT NOT NULL DEFAULT 'pending' CHECK(status IN ('pending', 'approved', 'rejected')),
            requested_at TEXT NOT NULL,
            reviewed_by TEXT,
            reviewed_at TEXT
        )
    """)

    seed_default_users(cursor)
    conn.commit()
    conn.close()
    snapshot_db_if_needed()


def login_required(roles=None):
    def decorator(fn):
        @wraps(fn)
        def wrapper(*args, **kwargs):
            role = session.get("role")
            if not role:
                if request.path.startswith("/api/"):
                    return jsonify({"status": "error", "message": "Login required."}), 401
                return redirect(url_for("login_page", next=request.path))
            if roles and role not in roles:
                if request.path.startswith("/api/"):
                    return jsonify({"status": "error", "message": "Forbidden for your role."}), 403
                if role == "faculty":
                    return redirect(url_for("projector"))
                return "Forbidden", 403
            return fn(*args, **kwargs)
        return wrapper
    return decorator


def effective_subject_for_user(requested_subject=None):
    role = session.get("role")
    if role == "faculty":
        return normalize_subject(session.get("subject_code"))
    if requested_subject and requested_subject.strip().upper() != "ALL":
        return normalize_subject(requested_subject)
    return "ALL"


def generate_slot_data(slot_number, subject_code=DEFAULT_SUBJECT):
    code = normalize_subject(subject_code)
    msg = f"{code}:{slot_number}".encode("utf-8")
    digest = hmac.new(QR_SECRET_KEY, msg, hashlib.sha256).hexdigest()
    token = f"{code}|{slot_number}|{digest[:16]}"
    pin = str((int(digest[16:20], 16) % 90) + 10)
    return token, pin


def is_session_frozen(subject_code, date_str):
    conn = get_db_connection()
    cursor = conn.cursor()
    cursor.execute(
        "SELECT frozen FROM session_freezes WHERE subject_code = ? AND date = ?",
        (subject_code, date_str),
    )
    row = cursor.fetchone()
    conn.close()
    return bool(row and row["frozen"] == 1)


# ---------------------------------------------------------------------------
# Pages
# ---------------------------------------------------------------------------

@app.route("/")
def index():
    return render_template("student.html", subjects=SUBJECTS)


@app.route("/login", methods=["GET", "POST"])
def login_page():
    next_url = request.args.get("next") or request.form.get("next") or ""
    error = None

    if request.method == "POST":
        username = (request.form.get("username") or "").strip().lower()
        password = request.form.get("password") or ""

        conn = get_db_connection()
        cursor = conn.cursor()
        cursor.execute(
            "SELECT id, username, password_hash, role, subject_code FROM users WHERE username = ?",
            (username,),
        )
        user = cursor.fetchone()
        conn.close()

        if user and check_password_hash(user["password_hash"], password):
            session.clear()
            session["user_id"] = user["id"]
            session["username"] = user["username"]
            session["role"] = user["role"]
            session["subject_code"] = user["subject_code"]

            if next_url.startswith("/") and not next_url.startswith("//"):
                if user["role"] == "faculty" and next_url.startswith("/admin"):
                    return redirect(url_for("projector"))
                return redirect(next_url)

            if user["role"] == "admin":
                return redirect(url_for("admin"))
            return redirect(url_for("projector"))

        error = "Invalid username or password."
        log_security_event("login_failed", detail=f"username={username}")

    portal_mode = (
        "admin" if next_url.startswith("/admin")
        else "projector" if next_url.startswith("/projector")
        else "general"
    )
    return render_template(
        "login.html",
        subjects=SUBJECTS,
        error=error,
        next_url=next_url,
        portal_mode=portal_mode,
    )


@app.route("/logout", methods=["GET", "POST"])
def logout():
    session.clear()
    return redirect(url_for("login_page"))


@app.route("/projector")
@login_required(roles={"faculty", "admin"})
def projector():
    role = session.get("role")
    locked_subject = normalize_subject(session.get("subject_code")) if role == "faculty" else None
    allowed_subjects = (
        [s for s in SUBJECTS if s["code"] == locked_subject]
        if locked_subject
        else SUBJECTS
    )
    return render_template(
        "projector.html",
        subjects=allowed_subjects,
        all_subjects=SUBJECTS,
        role=role,
        username=session.get("username"),
        locked_subject=locked_subject,
        subject_name_map=SUBJECT_NAME_MAP,
    )


@app.route("/admin")
@login_required(roles={"admin"})
def admin():
    return render_template(
        "admin.html",
        subjects=SUBJECTS,
        role=session.get("role"),
        username=session.get("username"),
    )


# ---------------------------------------------------------------------------
# Auth APIs
# ---------------------------------------------------------------------------

@app.route("/api/login", methods=["POST"])
def api_login():
    data = request.json or {}
    username = (data.get("username") or "").strip().lower()
    password = data.get("password") or ""

    conn = get_db_connection()
    cursor = conn.cursor()
    cursor.execute(
        "SELECT id, username, password_hash, role, subject_code FROM users WHERE username = ?",
        (username,),
    )
    user = cursor.fetchone()
    conn.close()

    if not user or not check_password_hash(user["password_hash"], password):
        log_security_event("login_failed", detail=f"api username={username}")
        return jsonify({"status": "error", "message": "Invalid credentials."}), 401

    session.clear()
    session["user_id"] = user["id"]
    session["username"] = user["username"]
    session["role"] = user["role"]
    session["subject_code"] = user["subject_code"]

    return jsonify({
        "status": "success",
        "username": user["username"],
        "role": user["role"],
        "subject_code": user["subject_code"],
    })


@app.route("/api/logout", methods=["POST"])
def api_logout():
    session.clear()
    return jsonify({"status": "success", "message": "Logged out."})


@app.route("/api/me", methods=["GET"])
def api_me():
    role = session.get("role")
    if not role:
        return jsonify({"authenticated": False}), 401
    return jsonify({
        "authenticated": True,
        "username": session.get("username"),
        "role": role,
        "subject_code": session.get("subject_code"),
    })


# ---------------------------------------------------------------------------
# Public / Student APIs
# ---------------------------------------------------------------------------

@app.route("/api/subjects", methods=["GET"])
def get_subjects():
    return jsonify({"subjects": SUBJECTS})


@app.route("/register_device", methods=["POST"])
@app.route("/api/register_device", methods=["POST"])
def register_device():
    data = request.get_json(silent=True) or {}
    roll_no = (data.get("roll_no") or data.get("usn") or "").strip().upper()
    name = (data.get("name") or data.get("full_name") or "").strip()
    credential_id = (data.get("credential_id") or "").strip()
    device_id = (data.get("device_id") or "").strip()

    if not is_valid_usn(roll_no):
        return jsonify({"status": "error", "message": "Invalid USN. Use format 3BRxxCSxxx."}), 400

    if not name:
        return jsonify({"status": "error", "message": "Full name is required."}), 400

    if not credential_id:
        return jsonify({"status": "error", "message": "Biometric credential is required."}), 400

    now_str = now_ist_str()
    conn = get_db_connection()
    cursor = conn.cursor()

    cursor.execute(
        """
        SELECT roll_no, credential_id, device_id, is_active
        FROM students
        WHERE roll_no = ? OR credential_id = ? OR (? != '' AND device_id = ?)
        """,
        (roll_no, credential_id, device_id, device_id),
    )
    matches = cursor.fetchall()

    student_row = None
    for row in matches:
        if row["roll_no"] == roll_no:
            student_row = row
        elif row["credential_id"] == credential_id or (device_id and row["device_id"] == device_id):
            conn.close()
            log_security_event(
                "duplicate_device_registration",
                roll_no=roll_no,
                severity="high",
                detail=f"Device already bound to {row['roll_no']}",
            )
            return jsonify({
                "status": "error",
                "message": "This phone is already registered to another student.",
            }), 409

        if student_row:
         if student_row["is_active"] == 0:
            # Allow deactivated student to reactivate by re-registering with biometrics
            cursor.execute(
                """
                UPDATE students
                SET name = ?,
                    credential_id = ?,
                    device_id = ?,
                    registered_at = ?,
                    is_active = 1,
                    deactivated_at = NULL,
                    deactivated_by = NULL
                WHERE roll_no = ?
                """,
                (name, credential_id, device_id or None, now_str, roll_no),
            )
            conn.commit()
            conn.close()
            snapshot_db_if_needed()
            log_security_event(
                "student_reactivated_self",
                roll_no=roll_no,
                severity="info",
                detail="Deactivated student re-registered with biometrics",
            )
            return jsonify({
                "status": "success",
                "message": "Account reactivated and biometric device registered.",
                "roll_no": roll_no,
                "device_bound": True,
            }), 200

        if student_row["credential_id"] and student_row["credential_id"] != credential_id:
            conn.close()
            log_security_event(
                "duplicate_student_device_registration",
                roll_no=roll_no,
                severity="warn",
                detail="Attempted to bind a second device to existing USN",
            )
            return jsonify({
                "status": "error",
                "message": "This USN is already registered to another device. Submit a device change request.",
            }), 409

        cursor.execute(
            """
            UPDATE students
            SET name = ?, device_id = COALESCE(device_id, ?), registered_at = COALESCE(registered_at, ?)
            WHERE roll_no = ?
            """,
            (name, device_id or None, now_str, roll_no),
        )

    else:
        try:
            cursor.execute(
                """
                INSERT INTO students (roll_no, name, credential_id, device_id, registered_at, is_active)
                VALUES (?, ?, ?, ?, ?, 1)
                """,
                (roll_no, name, credential_id, device_id or None, now_str),
            )
        except sqlite3.IntegrityError:
            conn.close()
            return jsonify({
                "status": "error",
                "message": "This phone or USN is already registered.",
            }), 409

    conn.commit()
    conn.close()
    snapshot_db_if_needed()

    return jsonify({
        "status": "success",
        "message": "Biometric device registered.",
        "roll_no": roll_no,
        "device_bound": True,
    }), 200


@app.route("/api/device_change_request", methods=["POST"])
def create_device_change_request():
    data = request.json or {}
    roll_no = (data.get("roll_no") or "").strip().upper()
    reason = (data.get("reason") or "").strip()
    new_device_id = (data.get("new_device_id") or "").strip()

    if not roll_no or not reason:
        return jsonify({"status": "error", "message": "Roll No and reason are required."}), 400
    if not is_valid_usn(roll_no):
        return jsonify({
            "status": "error",
            "message": "Invalid USN format. Use format like 3BR24CS001.",
        }), 400

    conn = get_db_connection()
    cursor = conn.cursor()
    cursor.execute("SELECT is_active FROM students WHERE roll_no = ?", (roll_no,))
    student_row = cursor.fetchone()
    if not student_row:
        conn.close()
        return jsonify({"status": "error", "message": "Student is not registered."}), 404
    if student_row["is_active"] == 0:
        conn.close()
        log_security_event("inactive_student_device_req", roll_no=roll_no, detail="Deactivated roll")
        return jsonify({
            "status": "error",
            "message": "Inactive students cannot request device changes.",
        }), 403

    now_str = now_ist_str()
    cursor.execute(
        """
        INSERT INTO device_change_requests (roll_no, reason, new_device_id, status, requested_at)
        VALUES (?, ?, ?, 'pending', ?)
        """,
        (roll_no, reason, new_device_id or None, now_str),
    )
    req_id = cursor.lastrowid
    conn.commit()
    conn.close()
    return jsonify({
        "status": "success",
        "request_id": req_id,
        "message": "Device change request submitted for admin approval.",
    })


@app.route("/api/mark_attendance", methods=["POST"])
def mark_attendance():
    data = request.json or {}
    roll_no = (data.get("roll_no") or "").strip().upper()
    credential_id = (data.get("credential_id") or "").strip()
    scanned_token = (data.get("token") or "").strip()
    entered_pin = str(data.get("pin") or "").strip()

    if not all([roll_no, credential_id, scanned_token, entered_pin]):
        return jsonify({"status": "error", "message": "Incomplete scan data."}), 400
    if not is_valid_usn(roll_no):
        return jsonify({
            "status": "error",
            "message": "Invalid USN format. Use format like 3BR24CS001.",
        }), 400

    try:
        raw_code, token_slot_str, _ = scanned_token.split("|")
        subject_code = normalize_subject(raw_code)
        token_slot = int(token_slot_str)
    except ValueError:
        log_security_event("invalid_qr_format", roll_no=roll_no, detail=scanned_token[:40])
        return jsonify({"status": "error", "message": "Invalid QR format."}), 400

    today = datetime.now(IST).strftime("%Y-%m-%d")
    if is_session_frozen(subject_code, today):
        return jsonify({
            "status": "error",
            "message": f"Attendance for {subject_code} is frozen by faculty.",
        }), 409

    if REQUIRE_GEOFENCE:
        lat = data.get("latitude")
        lng = data.get("longitude")
        acc = data.get("accuracy")
        try:
            lat_f = float(lat)
            lng_f = float(lng)
            acc_f = float(acc) if acc is not None else 9999.0
        except (TypeError, ValueError):
            log_security_event("gps_missing", roll_no=roll_no, subject_code=subject_code)
            return jsonify({"status": "error", "message": "Location permission is required."}), 400

        if acc_f > MAX_GPS_ACCURACY_M:
            log_security_event(
                "gps_low_accuracy",
                roll_no=roll_no,
                subject_code=subject_code,
                detail=f"accuracy={acc_f}m > {MAX_GPS_ACCURACY_M}m",
            )
            return jsonify({
                "status": "error",
                "message": f"GPS accuracy too low ({acc_f:.0f}m). Move near a window or retry.",
            }), 403

        dist_m = haversine_meters(CLASSROOM_LAT, CLASSROOM_LNG, lat_f, lng_f)
        if dist_m > GEOFENCE_RADIUS_M:
            log_security_event(
                "geofence_violation",
                roll_no=roll_no,
                subject_code=subject_code,
                detail=f"distance={dist_m:.1f}m > {GEOFENCE_RADIUS_M}m",
            )
            return jsonify({
                "status": "error",
                "message": f"Outside classroom geofence ({dist_m:.0f}m away).",
            }), 403

    conn = get_db_connection()
    cursor = conn.cursor()
    cursor.execute(
        "SELECT name, credential_id, is_active FROM students WHERE roll_no = ?",
        (roll_no,),
    )
    student = cursor.fetchone()

    if not student:
        conn.close()
        return jsonify({"status": "error", "message": "Student not registered."}), 404

    if student["is_active"] == 0:
        conn.close()
        log_security_event(
            "inactive_student_checkin",
            roll_no=roll_no,
            subject_code=subject_code,
            detail="Blocked check-in for deactivated student",
        )
        return jsonify({
            "status": "error",
            "message": "Student record is inactive/deactivated.",
        }), 403

    student_name = student["name"]
    if student["credential_id"] != credential_id:
        conn.close()
        log_security_event(
            "credential_mismatch",
            roll_no=roll_no,
            subject_code=subject_code,
            severity="high",
            detail="Proxy attempt blocked",
        )
        return jsonify({"status": "error", "message": "Device mismatch! Proxy attempt blocked."}), 403

    subject_name = SUBJECT_NAME_MAP[subject_code]
    current_slot = int(time.time() // SLOT_SECONDS)

    if token_slot > current_slot or (current_slot - token_slot) >= GRACE_SLOTS:
        conn.close()
        log_security_event("qr_expired", roll_no=roll_no, subject_code=subject_code)
        return jsonify({"status": "error", "message": "QR Expired! Scan live board again."}), 400

    expected_token, expected_pin = generate_slot_data(token_slot, subject_code)
    if not hmac.compare_digest(scanned_token, expected_token):
        conn.close()
        log_security_event("qr_forged", roll_no=roll_no, subject_code=subject_code, severity="high")
        return jsonify({"status": "error", "message": "Forged QR Token!"}), 403

    if entered_pin != expected_pin:
        conn.close()
        log_security_event("pin_mismatch", roll_no=roll_no, subject_code=subject_code)
        return jsonify({"status": "error", "message": "Wrong 2-Digit Classroom Code!"}), 400

    now_time = datetime.now(IST).strftime("%H:%M:%S")
    try:
        cursor.execute(
            """
            INSERT INTO attendance (roll_no, name, subject_code, subject_name, date, time)
            VALUES (?, ?, ?, ?, ?, ?)
            """,
            (roll_no, student_name, subject_code, subject_name, today, now_time),
        )
        conn.commit()
    except sqlite3.IntegrityError:
        conn.close()
        return jsonify({
            "status": "success",
            "message": f"Already marked present today for {subject_code} ({subject_name}), {student_name}!",
        })

    conn.close()
    return jsonify({
        "status": "success",
        "message": f"Attendance Marked for {subject_code} - {subject_name}! Welcome, {student_name} ({roll_no})",
    })


# ---------------------------------------------------------------------------
# Protected Faculty & Admin APIs
# ---------------------------------------------------------------------------

@app.route("/api/current_qr", methods=["GET"])
@login_required(roles={"faculty", "admin"})
def get_current_qr():
    requested = request.args.get("subject", DEFAULT_SUBJECT)
    if session.get("role") == "faculty":
        subject_code = normalize_subject(session.get("subject_code"))
    else:
        subject_code = normalize_subject(requested)

    subject_name = SUBJECT_NAME_MAP[subject_code]
    current_slot = int(time.time() // SLOT_SECONDS)
    token, pin = generate_slot_data(current_slot, subject_code)
    seconds_left = SLOT_SECONDS - (int(time.time()) % SLOT_SECONDS)
    today = datetime.now(IST).strftime("%Y-%m-%d")

    conn = get_db_connection()
    cursor = conn.cursor()
    cursor.execute(
        "SELECT COUNT(DISTINCT roll_no) AS present_cnt FROM attendance WHERE subject_code = ? AND date = ?",
        (subject_code, today),
    )
    present_today = cursor.fetchone()["present_cnt"]
    cursor.execute(
        "SELECT COUNT(*) AS enrolled_cnt FROM enrollments WHERE subject_code = ?",
        (subject_code,),
    )
    enrolled_count = cursor.fetchone()["enrolled_cnt"]
    conn.close()

    return jsonify({
        "token": token,
        "pin": pin,
        "seconds_left": seconds_left,
        "slot": current_slot,
        "subject_code": subject_code,
        "subject_name": subject_name,
        "locked_to_session": session.get("role") == "faculty",
        "frozen": is_session_frozen(subject_code, today),
        "present_today": present_today,
        "enrolled_count": enrolled_count,
    })


@app.route("/api/projector/freeze", methods=["GET", "POST"])
@login_required(roles={"faculty", "admin"})
def projector_freeze():
    requested = (request.json or {}).get("subject") if request.method == "POST" else request.args.get("subject")
    subject_code = (
        normalize_subject(session.get("subject_code"))
        if session.get("role") == "faculty"
        else normalize_subject(requested)
    )
    date_str = (
        ((request.json or {}).get("date") if request.method == "POST" else request.args.get("date"))
        or datetime.now(IST).strftime("%Y-%m-%d")
    ).strip()

    if request.method == "GET":
        return jsonify({
            "subject_code": subject_code,
            "date": date_str,
            "frozen": is_session_frozen(subject_code, date_str),
        })

    frozen_flag = 1 if bool((request.json or {}).get("frozen", True)) else 0
    now_str = now_ist_str()
    conn = get_db_connection()
    cursor = conn.cursor()
    cursor.execute(
        """
        INSERT INTO session_freezes (subject_code, date, frozen, updated_by, updated_at)
        VALUES (?, ?, ?, ?, ?)
        ON CONFLICT(subject_code, date) DO UPDATE SET
            frozen = excluded.frozen,
            updated_by = excluded.updated_by,
            updated_at = excluded.updated_at
        """,
        (subject_code, date_str, frozen_flag, session.get("username"), now_str),
    )
    conn.commit()
    conn.close()
    return jsonify({
        "status": "success",
        "subject_code": subject_code,
        "date": date_str,
        "frozen": bool(frozen_flag),
    })


@app.route("/api/faculty/roster", methods=["GET"])
@login_required(roles={"faculty", "admin"})
def get_faculty_roster():
    requested_subject = request.args.get("subject")
    subject_code = (
        normalize_subject(session.get("subject_code"))
        if session.get("role") == "faculty"
        else normalize_subject(requested_subject)
    )
    date_filter = (request.args.get("date") or datetime.now(IST).strftime("%Y-%m-%d")).strip()

    conn = get_db_connection()
    cursor = conn.cursor()

    cursor.execute(
        """
        SELECT e.roll_no, COALESCE(s.name, a.name, '') AS name, a.time AS marked_at
        FROM enrollments e
        LEFT JOIN students s ON s.roll_no = e.roll_no
        LEFT JOIN attendance a
            ON a.roll_no = e.roll_no AND a.subject_code = e.subject_code AND a.date = ?
        WHERE e.subject_code = ?
        ORDER BY e.roll_no ASC
        """,
        (date_filter, subject_code),
    )
    enrolled_rows = cursor.fetchall()

    cursor.execute(
        """
        SELECT roll_no, name, time AS marked_at
        FROM attendance
        WHERE subject_code = ? AND date = ?
        ORDER BY roll_no ASC
        """,
        (subject_code, date_filter),
    )
    present_rows = cursor.fetchall()

    cursor.execute(
        """
        SELECT roll_no, name
        FROM students
        WHERE is_active = 1
        ORDER BY roll_no ASC
        """,
    )
    registered_rows = cursor.fetchall()
    conn.close()

    present_map = {
        r["roll_no"]: {"roll_no": r["roll_no"], "name": r["name"], "marked_at": r["marked_at"]}
        for r in present_rows
    }

    if enrolled_rows:
        present = [
            {"roll_no": r["roll_no"], "name": r["name"], "marked_at": r["marked_at"]}
            for r in enrolled_rows
            if r["marked_at"] is not None
        ]
        absent = [
            {"roll_no": r["roll_no"], "name": r["name"]}
            for r in enrolled_rows
            if r["marked_at"] is None
        ]
        enrolled_count = len(enrolled_rows)
    else:
        present = list(present_map.values())
        absent = [
            {"roll_no": r["roll_no"], "name": r["name"]}
            for r in registered_rows
            if r["roll_no"] not in present_map
        ]
        enrolled_count = len(registered_rows)

    return jsonify({
        "subject_code": subject_code,
        "subject_name": SUBJECT_NAME_MAP[subject_code],
        "date": date_filter,
        "enrolled_count": enrolled_count,
        "present_count": len(present),
        "absent_count": len(absent),
        "present": present,
        "absent": absent,
    })



@app.route("/api/faculty/students", methods=["GET"])
@login_required(roles={"faculty", "admin"})
def get_faculty_subject_students():
    requested_subject = request.args.get("subject")
    if session.get("role") == "faculty":
        subject_code = normalize_subject(session.get("subject_code"))
    else:
        subject_code = normalize_subject(requested_subject)

    date_filter = (request.args.get("date") or "").strip()
    query = """
        SELECT
            roll_no,
            MAX(name) AS name,
            COUNT(*) AS sessions_count,
            MAX(date || ' ' || time) AS last_seen
        FROM attendance
        WHERE subject_code = ?
    """
    params = [subject_code]
    if date_filter and date_filter != "ALL":
        query += " AND date = ?"
        params.append(date_filter)
    query += " GROUP BY roll_no ORDER BY roll_no ASC"

    conn = get_db_connection()
    cursor = conn.cursor()
    cursor.execute(query, params)
    rows = cursor.fetchall()
    conn.close()

    students = [
        {
            "roll_no": r["roll_no"],
            "name": r["name"],
            "sessions_count": r["sessions_count"],
            "last_seen": r["last_seen"],
        }
        for r in rows
    ]
    return jsonify({
        "subject_code": subject_code,
        "subject_name": SUBJECT_NAME_MAP[subject_code],
        "count": len(students),
        "students": students,
    })


@app.route("/api/records", methods=["GET"])
@login_required(roles={"faculty", "admin"})
def get_records():
    subject_scope = effective_subject_for_user(request.args.get("subject"))
    date_filter = (request.args.get("date") or "").strip()
    usn_filter = (request.args.get("usn") or "").strip().upper()

    query = """
        SELECT id, roll_no, name, subject_code, subject_name, date, time
        FROM attendance
        WHERE 1=1
    """
    params = []

    if subject_scope != "ALL":
        query += " AND subject_code = ?"
        params.append(subject_scope)

    if date_filter and date_filter != "ALL":
        query += " AND date = ?"
        params.append(date_filter)

    if usn_filter:
        query += " AND UPPER(roll_no) LIKE ? ESCAPE '\\'"
        params.append(f"%{escape_like(usn_filter)}%")

    query += " ORDER BY date DESC, time DESC, id DESC"

    conn = get_db_connection()
    cursor = conn.cursor()
    cursor.execute(query, params)
    rows = cursor.fetchall()

    if subject_scope != "ALL":
        cursor.execute(
            "SELECT COUNT(DISTINCT roll_no) AS cnt FROM attendance WHERE subject_code = ?",
            (subject_scope,),
        )
        total_students = cursor.fetchone()["cnt"]
        cursor.execute(
            "SELECT DISTINCT date FROM attendance WHERE subject_code = ? ORDER BY date DESC",
            (subject_scope,),
        )
    else:
        cursor.execute("SELECT COUNT(*) AS cnt FROM students")
        total_students = cursor.fetchone()["cnt"]
        cursor.execute("SELECT DISTINCT date FROM attendance ORDER BY date DESC")

    dates = [r["date"] for r in cursor.fetchall()]
    conn.close()

    records = [
        {
            "id": r["id"],
            "roll_no": r["roll_no"],
            "name": r["name"],
            "subject_code": r["subject_code"],
            "subject_name": r["subject_name"] or SUBJECT_NAME_MAP.get(r["subject_code"], r["subject_code"]),
            "date": r["date"],
            "time": r["time"],
        }
        for r in rows
    ]
    return jsonify({
        "count": len(records),
        "total_students": total_students,
        "subject_scope": subject_scope,
        "dates": dates,
        "records": records,
    })


@app.route("/api/records/<int:record_id>", methods=["DELETE"])
@login_required(roles={"faculty", "admin"})
def delete_record(record_id):
    conn = get_db_connection()
    cursor = conn.cursor()

    cursor.execute("SELECT subject_code FROM attendance WHERE id = ?", (record_id,))
    row = cursor.fetchone()
    if not row:
        conn.close()
        return jsonify({"status": "error", "message": "Record not found."}), 404

    if session.get("role") == "faculty":
        allowed_subject = normalize_subject(session.get("subject_code"))
        if row["subject_code"] != allowed_subject:
            conn.close()
            return jsonify({"status": "error", "message": "Forbidden: different subject."}), 403

    cursor.execute("DELETE FROM attendance WHERE id = ?", (record_id,))
    conn.commit()
    conn.close()
    return jsonify({"status": "success", "message": "Attendance record deleted."})


@app.route("/api/export_csv")
@login_required(roles={"faculty", "admin"})
def export_csv():
    subject_scope = effective_subject_for_user(request.args.get("subject"))
    date_filter = (request.args.get("date") or "").strip()
    usn_filter = (request.args.get("usn") or "").strip().upper()

    query = """
        SELECT roll_no, name, subject_code, subject_name, date, time
        FROM attendance
        WHERE 1=1
    """
    params = []
    file_parts = ["attendance"]

    if subject_scope != "ALL":
        query += " AND subject_code = ?"
        params.append(subject_scope)
        file_parts.append(subject_scope)

    if date_filter and date_filter != "ALL":
        query += " AND date = ?"
        params.append(date_filter)
        file_parts.append(date_filter)
    else:
        file_parts.append("all_dates")

    if usn_filter:
        query += " AND UPPER(roll_no) LIKE ? ESCAPE '\\'"
        params.append(f"%{escape_like(usn_filter)}%")
        safe_usn = "".join(ch for ch in usn_filter if ch.isalnum() or ch in ("-", "_"))
        if safe_usn:
            file_parts.append(safe_usn)

    query += " ORDER BY date DESC, time DESC"

    conn = get_db_connection()
    cursor = conn.cursor()
    cursor.execute(query, params)
    rows = cursor.fetchall()
    conn.close()

    output = io.StringIO()
    writer = csv.writer(output)
    writer.writerow(["Roll No", "Student Name", "Subject Code", "Subject Name", "Date", "Time"])
    for r in rows:
        sub_name = r["subject_name"] or SUBJECT_NAME_MAP.get(r["subject_code"], r["subject_code"])
        writer.writerow([r["roll_no"], r["name"], r["subject_code"], sub_name, r["date"], r["time"]])

    filename = "_".join(file_parts) + ".csv"
    return Response(
        output.getvalue(),
        mimetype="text/csv",
        headers={"Content-Disposition": f"attachment;filename={filename}"},
    )


# ---------------------------------------------------------------------------
# Admin-Only Analytics, Security & Device Management APIs
# ---------------------------------------------------------------------------

@app.route("/api/analytics/shortage", methods=["GET"])
@login_required(roles={"admin"})
def attendance_shortage():
    threshold = float(request.args.get("threshold", "75.0"))
    subject_filter = request.args.get("subject")
    subject_code = (
        normalize_subject(subject_filter)
        if subject_filter and subject_filter.strip().upper() != "ALL"
        else None
    )

    conn = get_db_connection()
    cursor = conn.cursor()

    if subject_code:
        cursor.execute(
            "SELECT COUNT(DISTINCT date) AS total_classes FROM attendance WHERE subject_code = ?",
            (subject_code,),
        )
        total_classes = cursor.fetchone()["total_classes"]

        cursor.execute(
            """
            SELECT e.roll_no, COALESCE(s.name, '') AS name, e.subject_code,
                   COUNT(a.id) AS attended
            FROM enrollments e
            LEFT JOIN students s ON s.roll_no = e.roll_no
            LEFT JOIN attendance a
                ON a.roll_no = e.roll_no AND a.subject_code = e.subject_code
            WHERE e.subject_code = ?
            GROUP BY e.roll_no, e.subject_code
            """,
            (subject_code,),
        )
        rows = cursor.fetchall()
        conn.close()

        at_risk = []
        for r in rows:
            pct = (r["attended"] / total_classes * 100.0) if total_classes > 0 else 0.0
            if pct < threshold:
                at_risk.append({
                    "roll_no": r["roll_no"],
                    "name": r["name"],
                    "subject_code": r["subject_code"],
                    "attended": r["attended"],
                    "total_classes": total_classes,
                    "percentage": round(pct, 1),
                })
        return jsonify({"threshold": threshold, "subject_code": subject_code, "students": at_risk})

    at_risk = []
    for subj in SUBJECTS:
        code = subj["code"]
        cursor.execute(
            "SELECT COUNT(DISTINCT date) AS total_classes FROM attendance WHERE subject_code = ?",
            (code,),
        )
        total_classes = cursor.fetchone()["total_classes"]
        cursor.execute(
            """
            SELECT e.roll_no, COALESCE(s.name, '') AS name, COUNT(a.id) AS attended
            FROM enrollments e
            LEFT JOIN students s ON s.roll_no = e.roll_no
            LEFT JOIN attendance a
                ON a.roll_no = e.roll_no AND a.subject_code = e.subject_code
            WHERE e.subject_code = ?
            GROUP BY e.roll_no
            """,
            (code,),
        )
        for r in cursor.fetchall():
            pct = (r["attended"] / total_classes * 100.0) if total_classes > 0 else 0.0
            if pct < threshold:
                at_risk.append({
                    "roll_no": r["roll_no"],
                    "name": r["name"],
                    "subject_code": code,
                    "attended": r["attended"],
                    "total_classes": total_classes,
                    "percentage": round(pct, 1),
                })
    conn.close()
    return jsonify({"threshold": threshold, "subject_code": "ALL", "students": at_risk})


@app.route("/api/security_events", methods=["GET"])
@login_required(roles={"admin"})
def get_security_events():
    limit = min(int(request.args.get("limit", "100")), 500)
    conn = get_db_connection()
    cursor = conn.cursor()
    cursor.execute(
        """
        SELECT id, event_type, severity, roll_no, subject_code, ip_address, detail, created_at
        FROM security_events
        ORDER BY id DESC
        LIMIT ?
        """,
        (limit,),
    )
    rows = cursor.fetchall()
    conn.close()
    return jsonify({
        "count": len(rows),
        "events": [dict(r) for r in rows],
    })


@app.route("/api/device_change_requests", methods=["GET"])
@login_required(roles={"admin"})
def list_device_change_requests():
    status_filter = (request.args.get("status") or "pending").strip().lower()
    conn = get_db_connection()
    cursor = conn.cursor()
    if status_filter == "all":
        cursor.execute("SELECT * FROM device_change_requests ORDER BY id DESC")
    else:
        cursor.execute(
            "SELECT * FROM device_change_requests WHERE status = ? ORDER BY id DESC",
            (status_filter,),
        )
    rows = cursor.fetchall()
    conn.close()
    return jsonify({"count": len(rows), "requests": [dict(r) for r in rows]})


@app.route("/api/device_change_requests/<int:req_id>/approve", methods=["POST"])
@login_required(roles={"admin"})
def approve_device_change_request(req_id):
    now_str = now_ist_str()
    conn = get_db_connection()
    cursor = conn.cursor()
    cursor.execute("SELECT * FROM device_change_requests WHERE id = ?", (req_id,))
    req_row = cursor.fetchone()
    if not req_row:
        conn.close()
        return jsonify({"status": "error", "message": "Request not found."}), 404

    roll_no = req_row["roll_no"]
    cursor.execute("SELECT is_active FROM students WHERE roll_no = ?", (roll_no,))
    student_row = cursor.fetchone()
    if student_row and student_row["is_active"] == 0:
        conn.close()
        return jsonify({
            "status": "error",
            "message": f"Cannot approve device change for inactive student {roll_no}.",
        }), 403

    cursor.execute("DELETE FROM students WHERE roll_no = ?", (roll_no,))
    cursor.execute(
        """
        UPDATE device_change_requests
        SET status = 'approved', reviewed_by = ?, reviewed_at = ?
        WHERE id = ?
        """,
        (session.get("username"), now_str, req_id),
    )
    conn.commit()
    conn.close()
    return jsonify({
        "status": "success",
        "message": f"Approved and reset device lock for {roll_no}.",
    })


@app.route("/api/students/<roll_no>/deactivate", methods=["POST"])
@login_required(roles={"admin"})
def deactivate_student(roll_no):
    clean_roll = (roll_no or "").strip().upper()
    if not clean_roll:
        return jsonify({"status": "error", "message": "Invalid Roll No."}), 400

    now_str = now_ist_str()
    actor = session.get("username", "admin")

    conn = get_db_connection()
    cursor = conn.cursor()
    cursor.execute("SELECT roll_no FROM students WHERE roll_no = ?", (clean_roll,))
    if not cursor.fetchone():
        conn.close()
        return jsonify({"status": "error", "message": "Student not found."}), 404

    cursor.execute(
        """
        UPDATE students
        SET is_active = 0,
            device_id = NULL,
            deactivated_at = ?,
            deactivated_by = ?
        WHERE roll_no = ?
        """,
        (now_str, actor, clean_roll),
    )
    cursor.execute("DELETE FROM enrollments WHERE roll_no = ?", (clean_roll,))
    conn.commit()
    conn.close()

    log_security_event(
        "student_deactivated",
        roll_no=clean_roll,
        severity="info",
        detail=f"Deactivated by {actor}; attendance history preserved",
    )
    snapshot_db_if_needed()
    return jsonify({
        "status": "success",
        "message": f"Student {clean_roll} deactivated. Past attendance logs were preserved.",
    })


@app.route("/api/students/<roll_no>/reactivate", methods=["POST"])
@login_required(roles={"admin"})
def reactivate_student(roll_no):
    clean_roll = (roll_no or "").strip().upper()
    if not clean_roll:
        return jsonify({"status": "error", "message": "Invalid Roll No."}), 400

    conn = get_db_connection()
    cursor = conn.cursor()
    cursor.execute(
        """
        UPDATE students
        SET is_active = 1,
            deactivated_at = NULL,
            deactivated_by = NULL
        WHERE roll_no = ?
        """,
        (clean_roll,),
    )
    updated = cursor.rowcount
    conn.commit()
    conn.close()

    if updated == 0:
        return jsonify({"status": "error", "message": "Student not found."}), 404

    return jsonify({"status": "success", "message": f"Student {clean_roll} reactivated."})


@app.route("/api/device_change_requests/<int:req_id>/reject", methods=["POST"])
@login_required(roles={"admin"})
def reject_device_change_request(req_id):
    now_str = now_ist_str()
    conn = get_db_connection()
    cursor = conn.cursor()
    cursor.execute(
        """
        UPDATE device_change_requests
        SET status = 'rejected', reviewed_by = ?, reviewed_at = ?
        WHERE id = ?
        """,
        (session.get("username"), now_str, req_id),
    )
    updated = cursor.rowcount
    conn.commit()
    conn.close()
    if updated == 0:
        return jsonify({"status": "error", "message": "Request not found."}), 404
    return jsonify({"status": "success", "message": "Device change request rejected."})


@app.route("/api/students", methods=["GET"])
@login_required(roles={"admin"})
def get_students():
    usn_filter = (request.args.get("usn") or "").strip().upper()

    query = """
        SELECT roll_no, name, registered_at, is_active, deactivated_at, deactivated_by
        FROM students
        WHERE 1=1
    """
    params = []

    if usn_filter:
        query += " AND UPPER(roll_no) LIKE ? ESCAPE '\\'"
        params.append(f"%{escape_like(usn_filter)}%")

    query += " ORDER BY roll_no ASC"

    conn = get_db_connection()
    cursor = conn.cursor()
    cursor.execute(query, params)
    rows = cursor.fetchall()
    conn.close()

    students = [
        {
            "roll_no": r["roll_no"],
            "name": r["name"],
            "registered_at": r["registered_at"] or "",
            "is_active": int(r["is_active"] if r["is_active"] is not None else 1),
            "deactivated_at": r["deactivated_at"] or "",
            "deactivated_by": r["deactivated_by"] or "",
        }
        for r in rows
    ]
    return jsonify({"count": len(students), "students": students})


@app.route("/api/students/<roll_no>", methods=["DELETE"])
@login_required(roles={"admin"})
def reset_student_device(roll_no):
    clean_roll = (roll_no or "").strip().upper()
    if not clean_roll:
        return jsonify({"status": "error", "message": "Invalid Roll No."}), 400

    conn = get_db_connection()
    cursor = conn.cursor()
    cursor.execute("DELETE FROM students WHERE roll_no = ?", (clean_roll,))
    deleted = cursor.rowcount
    conn.commit()
    conn.close()

    if deleted == 0:
        return jsonify({"status": "error", "message": "Registered student not found."}), 404

    return jsonify({
        "status": "success",
        "message": f"Device lock reset for {clean_roll}. Attendance history was preserved.",
    })


init_db()
if __name__ == "__main__":
    app.run(host="0.0.0.0", port=5000, debug=True)
