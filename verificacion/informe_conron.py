"""Distingue aceptacion, limites conocidos y errores del control con-ron informativo."""
from pathlib import Path
import json
import re
import sys


def classify(code, stdout, stderr):
    lines = [s for s in (stdout+'\n'+stderr).splitlines()
             if re.match(r'^con-ron: (accepted |rejected: |declined: |error: )', s)]
    status = 'error'
    if code == 1:
        status = 'rejected'
    elif len(lines) == 1:
        line = lines[0]
        if code == 0 and re.fullmatch(
                r'con-ron: accepted \d+ declarations \(--verified\)( t=[0-9.]+s)?', line):
            status = 'accepted'
        elif code == 3 and line.startswith('con-ron: error: fuel exhausted: '):
            status = 'declined'
        elif code == 2 and any(line.startswith('con-ron: declined: '+prefix) for prefix in (
                'in-process model of ', 'reflexive member ', 'mutual inductive ',
                'nested inductive ', 'unsupported inductive ')):
            status = 'declined'
    return dict(checker='con-ron',status=status,exit_code=code,
                accepted=(status=='accepted'),advisory=True,
                detail=(stdout+'\n'+stderr).strip()[-2000:])


if __name__ == '__main__':
    code = int(sys.argv[1])
    result = classify(code,Path(sys.argv[2]).read_text(errors='replace'),
                      Path(sys.argv[3]).read_text(errors='replace'))
    Path('logs/conron.json').write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
    print(json.dumps(result))
    # Un limite conocido no significa aceptacion. Rechazos y errores desconocidos bloquean.
    raise SystemExit(0 if result['status'] in ('accepted','declined') else 1)
