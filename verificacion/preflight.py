"""Revisa fuentes, preservacion y hashes; no sustituye Comparator ni Palomar."""
from pathlib import Path
import hashlib
import json
import os
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
files = []
for directory, dirs, names in os.walk(ROOT):
    dirs[:] = [name for name in dirs if name not in ('.git', '.lake', '__pycache__')]
    files.extend(Path(directory)/name for name in names)
leans = [p for p in files if p.suffix == '.lean']
for p in leans:
    source = p.read_text(encoding='utf-8')
    if not re.search(r'^module\s*$', source, re.M):
        raise RuntimeError('Falta module: '+str(p))
    if len(source.splitlines()) > 10000 or p.is_symlink():
        raise RuntimeError('Fuente no admitida: '+str(p))
    if p.name != 'Challenge.lean' and re.search(r'^\s*(sorry|admit|axiom)\b', source, re.M):
        raise RuntimeError('Admision fuera del desafio: '+str(p))
challenge = (ROOT/'Challenge.lean').read_text(encoding='utf-8')
if len(challenge.splitlines()) > 1000 or len(challenge.encode('utf-8')) > 100*1024:
    raise RuntimeError('Challenge excede los limites')
imports = re.findall(r'^public import (\S+)', challenge, re.M)
if not imports or any(not name.startswith('Mathlib.') for name in imports):
    raise RuntimeError('Imports directos no admitidos en Challenge')
if len(re.findall(r'^\s*sorry\s*$', challenge, re.M)) != 2:
    raise RuntimeError('Se esperan exactamente dos admisiones deliberadas')
config = json.loads((ROOT/'comparator.json').read_text(encoding='utf-8'))
if config['definition_names'] != []:
    raise RuntimeError('No existen huecos de definicion')
if config['theorem_names'] != ['C1aBounds.lower_bound', 'C1aBounds.upper_bound']:
    raise RuntimeError('Teoremas inesperados')
original = json.loads((ROOT/'procedencia.json').read_text(encoding='utf-8'))
protected = 0
for entry in original['archivos']:
    if entry['destination'].startswith(('MathlibLab/', 'certificados/')):
        p = ROOT/entry['destination']
        if hashlib.sha256(p.read_bytes()).hexdigest() != entry['sha256']:
            raise RuntimeError('Fuente congelada alterada: '+entry['destination'])
        protected += 1
manifest_files = sorted(p for p in files
                        if p.name != 'SHA256SUMS' and 'logs' not in p.relative_to(ROOT).parts)
if '--actualizar-manifiesto' in sys.argv:
    (ROOT/'SHA256SUMS').write_text(''.join(
        hashlib.sha256(p.read_bytes()).hexdigest()+'  '+p.relative_to(ROOT).as_posix()+'\n'
        for p in manifest_files),encoding='utf-8',newline='\n')
expected = {p.relative_to(ROOT).as_posix() for p in manifest_files}
entries = [line.split('  ',1) for line in
           (ROOT/'SHA256SUMS').read_text(encoding='utf-8').splitlines()]
if {name for _,name in entries} != expected:
    raise RuntimeError('Inventario SHA256SUMS incompleto')
for digest,name in entries:
    if hashlib.sha256((ROOT/name).read_bytes()).hexdigest() != digest:
        raise RuntimeError('Hash incorrecto: '+name)
for p in [ROOT/'README.md', ROOT/'docs/puente_oficial.md']:
    for target in re.findall(r'\]\(([^)]+)\)',p.read_text(encoding='utf-8')):
        if not target.startswith(('https://','http://','#')):
            if not (p.parent/target.split('#')[0]).exists():
                raise RuntimeError('Enlace inexistente: '+target)
report = dict(estado='correcto',modulos_lean=len(leans),
              archivos_congelados_conservados=protected,hashes=len(entries),
              challenge_admisiones_deliberadas=2,comparator='no ejecutado por este preflight; ver logs/validacion_linux.json')
(ROOT/'logs/preflight_local.json').write_text(json.dumps(report,indent=2)+'\n',
                                           encoding='utf-8',newline='\n')
print(json.dumps(report))
