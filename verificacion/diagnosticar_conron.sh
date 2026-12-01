#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
[[ "$(uname -s)" == Linux ]] || exit 2
prefix=$(lean --print-prefix)
export_path="$PWD/.lake/conron-export.ndjson"
mkdir -p logs
printf '\n[etapa] Exportacion adicional para el diagnostico con-ron\n'
timeout 5m bwrap --die-with-parent --unshare-net --ro-bind / / --dev /dev --proc /proc \
  --chdir "$PWD" lake env leanexport Solution -- C1aBounds.lower_bound C1aBounds.upper_bound \
  > "$export_path"
sha256sum "$export_path"
printf '\n[etapa] con-ron informativo, aislado y sin red\n'
ulimit -v 8388608
set +e
timeout 8m bwrap --die-with-parent --unshare-net --ro-bind / / --dev /dev --proc /proc \
  --chdir "$PWD" "$prefix/bin/con-ron" "$export_path" > logs/conron.out 2> logs/conron.err
result=$?
set -e
python3 verificacion/informe_conron.py "$result" logs/conron.out logs/conron.err
