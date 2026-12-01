"""Comprueba el cuerpo de C1a contra la expresion oficial fijada."""
from pathlib import Path
import hashlib
import json
import re
import sys
import urllib.request

ROOT = Path(__file__).resolve().parents[1]
meta = json.loads((ROOT/'docs/fuente_oficial.json').read_text(encoding='utf-8'))
pattern = r'noncomputable def C1a\b[^=]*:=\s*(.*?)(?=\n/--|\nend Constant1a)'
canonical = lambda expression: ''.join(expression.split())
for name in ('C1aBounds/Defs.lean', 'Challenge.lean'):
    source = (ROOT/name).read_text(encoding='utf-8')
    found = re.search(pattern, source, re.S)
    if not found or canonical(found.group(1)) != canonical(meta['expression']):
        raise RuntimeError('Definicion diferente: '+name)
if '--fetch' in sys.argv:
    data = urllib.request.urlopen(meta['url']).read()
    if hashlib.sha256(data).hexdigest() != meta['sha256_source']:
        raise RuntimeError('Hash de la fuente oficial diferente')
    found = re.search(pattern, data.decode('utf-8'), re.S)
    if not found or canonical(found.group(1)) != canonical(meta['expression']):
        raise RuntimeError('Expresion de la fuente oficial diferente')
print('Definicion oficial y Challenge: cuerpos identicos; commit '+meta['commit'])
