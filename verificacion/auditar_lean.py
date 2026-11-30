"""Audita los axiomas de los dos teoremas públicos de la exportación."""
import json
from pathlib import Path
import re
import shutil
import subprocess

ROOT = Path(__file__).resolve().parents[1]
lake = shutil.which("lake") or str(Path.home()/".elan/bin/lake.exe")
source = "import Solution\n#print axioms C1aBounds.lower_bound\n#print axioms C1aBounds.upper_bound\n"
r = subprocess.run([lake,"env","lean","--stdin"],cwd=ROOT,input=source,
                   capture_output=True,text=True,encoding="utf-8",check=True)
matches = re.findall(r"'([^']+)' depends on axioms: \[([^]]*)\]",r.stdout)
if {n for n,a in matches} != {"C1aBounds.lower_bound","C1aBounds.upper_bound"}:
    raise RuntimeError(r.stdout + r.stderr)
for name, axioms in matches:
    if not set(axioms.replace(","," ").split()) <= {"propext","Classical.choice","Quot.sound"}:
        raise RuntimeError((name,axioms))
(ROOT/"logs").mkdir(exist_ok=True)
(ROOT/"logs/axiomas.json").write_text(json.dumps(dict(matches),indent=2),encoding="utf-8")
print(r.stdout)
