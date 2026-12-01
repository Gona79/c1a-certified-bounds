"""Valida metadatos contra el esquema oficial fijado y controles locales de Palomar."""
from pathlib import Path
import hashlib
import json
import re
import urllib.request

import jsonschema
import yaml

ROOT = Path(__file__).resolve().parents[1]
metadata = yaml.safe_load((ROOT/'formalization.yaml').read_text(encoding='utf-8'))
pin = json.loads((ROOT/'verificacion/esquema_metadatos.json').read_text(encoding='utf-8'))
raw = urllib.request.urlopen(pin['url'], timeout=30).read()
if hashlib.sha256(raw).hexdigest() != pin['sha256']:
    raise RuntimeError('El esquema oficial no coincide con el SHA-256 fijado')
schema = json.loads(raw)
jsonschema.Draft7Validator.check_schema(schema)
jsonschema.Draft7Validator(schema).validate(metadata)
project = metadata['project']
assert metadata['version'] == 'v0.4'
assert project['authors'] and project['responsible_maintainers']
assert project['license'] == 'MIT'
assert 'Permission is hereby granted, free of charge' in (ROOT/'LICENSE').read_text()
assert (ROOT/'LICENSES/Apache-2.0.txt').is_file()
assert 1 <= len(metadata['classification']['arxiv']) <= 2
assert 1 <= len(metadata['classification']['msc2020']) <= 8
assert all(re.fullmatch(r'\d{2}[A-Z]\d{2}', c)
           for c in metadata['classification']['msc2020'])
assert metadata['status']['sorry_count'] == 0
assert metadata['status']['sorry_in_definitions'] == 0
assert set(metadata['status']['axioms']) == {'propext','Classical.choice','Quot.sound'}
sources = metadata['sources']
assert all(s.get('relationship') in
           {'formalizes','adapts','independently-proves','background','other'} for s in sources)
original = [s for s in sources if s.get('type') == 'original-proof']
if original:
    assert len(original) == 1 and original[0]['relationship'] == 'other'
    assert all(s['relationship'] in {'background','other'} for s in sources)
else:
    assert any(s['relationship'] in {'formalizes','adapts','independently-proves'}
               for s in sources)
text = (ROOT/'formalization.yaml').read_text(encoding='utf-8')
assert 'TEMPLATE:' not in text
report = dict(estado='correcto',schema_commit=pin['commit'],schema_sha256=pin['sha256'],
              alcance='Esquema JSON oficial y controles locales; no equivale a aceptacion Palomar')
(ROOT/'logs').mkdir(exist_ok=True)
(ROOT/'logs/metadatos.json').write_text(json.dumps(report,indent=2)+'\n',
                                      encoding='utf-8',newline='\n')
print(json.dumps(report))
