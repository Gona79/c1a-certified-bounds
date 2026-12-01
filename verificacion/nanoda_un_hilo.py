#!/usr/bin/env python3
"""Ejecuta el NanoDa del toolchain con un hilo, conservando la configuracion restante."""
from pathlib import Path
import json
import subprocess
import sys
import tempfile

binary = Path(sys.argv[1])
original = json.loads(Path(sys.argv[2]).read_text(encoding='utf-8'))
limited = dict(original)
limited['num_threads'] = 1
assert {k:v for k,v in limited.items() if k != 'num_threads'} == {
    k:v for k,v in original.items() if k != 'num_threads'}
with tempfile.TemporaryDirectory(prefix='c1a-nanoda-') as directory:
    config = Path(directory)/'config.json'
    config.write_text(json.dumps(limited),encoding='utf-8')
    print('[recursos] NanoDa num_threads=1; exportacion y axiomas sin cambios',
          file=sys.stderr,flush=True)
    result = subprocess.run([str(binary),str(config)],check=False)
    raise SystemExit(result.returncode)
