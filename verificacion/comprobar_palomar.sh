#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
if [[ "$(uname -s)" != Linux ]]; then
  echo "Comparator requiere Linux con bubblewrap." >&2
  exit 2
fi
for command in bwrap lake lean python3; do
  command -v "$command" >/dev/null || { echo "Falta $command" >&2; exit 2; }
done
if [[ -e .lake ]]; then
  echo "Usar un clon limpio sin .lake para esta comprobacion." >&2
  exit 2
fi
prefix=$(lean --print-prefix)
for kernel in nanoda_bin con-ron; do
  test -x "$prefix/bin/$kernel" || { echo "Falta $kernel" >&2; exit 2; }
done
config=$(mktemp)
trap 'rm -f "$config"' EXIT
python3 - "$config" "$prefix" <<'PY'
import json
import pathlib
import sys
config = json.loads(pathlib.Path('comparator.json').read_text())
prefix = pathlib.Path(sys.argv[2])
config['external_kernels'] = {
    'nanoda': [str(prefix/'bin/nanoda_bin')],
    'con-ron': [str(prefix/'bin/con-ron')],
}
pathlib.Path(sys.argv[1]).write_text(json.dumps(config))
PY
# Obtener solo la cache de dependencias fijadas, partiendo del clon limpio.
lake exe cache get
lake comparator --config "$config"
