"""Run from this directory with Python 3.9+ after lake build.

Each entry in Audit.lean is verified in an isolated Lean process so that
independent modules sharing internal auxiliary names do not collide.
"""
import re
import subprocess
import sys
from pathlib import Path

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}

audit_text = Path("Audit.lean").read_text(encoding="utf8")
imports = set(re.findall(r"^import\s+(\S+)", audit_text, re.M))
checks = re.findall(r"^#check\s+(\S+)", audit_text, re.M)
prints = re.findall(r"^#print\s+axioms\s+(\S+)", audit_text, re.M)

if not checks or checks != prints:
    sys.exit("Audit.lean mismatch between #check and #print axioms entries")
missing_imports = sorted(set(checks) - imports)
if missing_imports:
    sys.exit(f"Audit.lean missing matching imports for: {missing_imports}")

for name in checks:
    snippet = f"import {name}\n#check {name}\n#print axioms {name}\n"
    run = subprocess.run(
        ["lake", "env", "lean", "--stdin"],
        input=snippet.encode("utf8"),
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
    )
    out = run.stdout.decode("utf8", errors="replace")
    sys.stdout.write(out)
    if run.returncode != 0:
        sys.exit(f"{name}: Lean exited with status {run.returncode}")
    if re.search(rf"'{re.escape(name)}'\s+does not depend on any axioms", out):
        used = set()
    else:
        reports = re.findall(r"'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]", out, re.S)
        if len(reports) != 1 or reports[0][0] != name:
            sys.exit(f"{name}: missing or unexpected audit result")
        raw_axioms = reports[0][1].strip()
        used = {a.strip() for a in raw_axioms.split(",") if a.strip()} if raw_axioms else set()
    bad = used - ALLOWED
    if bad:
        sys.exit(f"{name}: unexpected axioms {sorted(bad)}")

print(f"PASS: {len(checks)} declarations")
