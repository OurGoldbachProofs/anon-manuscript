"""Run from this directory with Python 3.9+ after lake build."""
import re, subprocess, sys
from pathlib import Path
names=re.findall(r"^#check (\S+)",Path("Audit.lean").read_text(encoding="utf8"),re.M)
run=subprocess.run(["lake","env","lean","Audit.lean"],stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
sys.stdout.buffer.write(run.stdout)
run.check_returncode()
reports=re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",run.stdout.decode("utf8"))
allowed={"propext","Classical.choice","Quot.sound"}
if not names or len(reports)!=len(names) or set(names)!={k for k,_ in reports}:
    sys.exit("Missing or duplicate audit result")
for k,v in reports:
    bad=set(map(str.strip,v.split(",")))-allowed
    if bad: sys.exit(f"{k}: unexpected axioms {bad}")
print(f"PASS: {len(names)} declarations")
