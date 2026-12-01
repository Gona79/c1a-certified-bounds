#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
[[ "$(uname -s)" == Linux ]] || { echo "Se requiere Linux." >&2; exit 2; }
for command in bwrap lake lean python3 script timeout; do
  command -v "$command" >/dev/null || { echo "Falta $command" >&2; exit 2; }
done
[[ ! -e .lake ]] || { echo "Se requiere un clon inicialmente sin .lake." >&2; exit 2; }
prefix=$(lean --print-prefix)
test -x "$prefix/bin/nanoda_bin"
config=$(mktemp /tmp/c1a-comparator.XXXXXX)
monitor_pid=""
trap '[[ -z "$monitor_pid" ]] || kill "$monitor_pid" 2>/dev/null || true; rm -f "$config"' EXIT
python3 - "$config" "$prefix" <<'PY'
import json, pathlib, sys
config = json.loads(pathlib.Path('comparator.json').read_text())
config['external_kernels'] = {'nanoda': [str(pathlib.Path('verificacion/nanoda_un_hilo.py').resolve()), str(pathlib.Path(sys.argv[2])/'bin/nanoda_bin')]}
pathlib.Path(sys.argv[1]).write_text(json.dumps(config))
PY
printf '\n[etapa] Descargar cache de dependencias fijadas\n'
timeout 10m lake exe cache get
printf '\n[etapa] Comparator obligatorio: enunciados, axiomas, Lean y NanoDa\n'
# La terminal virtual hace visibles las etapas sin forzar el buffer del exportador.
printf -v compare_command 'timeout 30m lake comparator --config %q' "$config"
script --quiet --return --flush --command "$compare_command" /dev/null &
checker_pid=$!
(
  while kill -0 "$checker_pid" 2>/dev/null; do
    sleep 30
    printf '\n[diagnostico %s] procesos, segundos de CPU y memoria RSS en KiB\n' "$(date -u +%FT%TZ)"
    ps -eo pid,ppid,etime,time,rss,comm | awk 'NR == 1 || /lake|lean|nanoda|con-ron/' || true
    free -m || true
  done
) &
monitor_pid=$!
set +e
wait "$checker_pid"
result=$?
set -e
kill "$monitor_pid" 2>/dev/null || true
wait "$monitor_pid" 2>/dev/null || true
monitor_pid=""
printf '\n[resultado] Comparator obligatorio: codigo %s\n' "$result"
exit "$result"
