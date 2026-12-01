# Reproducción

Lean 4 v4.37.0-rc1 y Mathlib están fijados en lean-toolchain y lake-manifest.json.
Los certificados se incluyen en el repositorio. La reproducción local usa Python 3.13 y las versiones fijadas en requirements.txt.

```powershell
python -m pip install -r requirements.txt
python verificacion/comprobar.py
python verificacion/auditar_inferior_independiente.py certificados/inferior.json
python verificacion/ntt_independiente.py
python verificacion/controles_negativos.py
lake exe cache get
lake build
lake env lean -DwarningAsError=true Solution.lean
python verificacion/auditar_lean.py
```

En esta máquina se comparte temporalmente la caché existente mediante una unión
de directorios .lake. Esa unión se excluye de Git. El clon publicado requiere
obtener las dependencias con Lake. La reproducción Linux desde un clon sin caché local está registrada en
`logs/validacion_linux.json`.

Los tiempos y resultados de este paquete se guardan en logs. La prueba superior
puede consumir varios GB de memoria y varios minutos. Las mediciones anteriores
del laboratorio están en docs/validacion_laboratorio.md.

## Puente oficial y Comparator

La definición fijada y el desafío se comprueban con:

```powershell
python verificacion/verificar_definicion_oficial.py --fetch
python verificacion/preflight.py
lake env lean Challenge.lean
```

Challenge debe emitir exactamente dos advertencias de admisión deliberada.
Esas admisiones no se importan desde Solution. El build y la auditoría del puente
están en `logs/build_puente.log`, `logs/solution_puente.log` y `logs/axiomas.json`.
La reconstrucción del testigo superior reforzado registró 1248 segundos en
`logs/build_puente_superior.log`; el tiempo depende de memoria y caché disponibles.

Para Comparator se necesita un clon nuevo en Linux, sin `.lake`, con el toolchain
fijado y bubblewrap disponibles. El comando preparado es:

```bash
bash verificacion/comprobar_palomar.sh
```

El script exige una caché inicialmente ausente y ejecuta Comparator con Lean y
NanoDa. Ambos aceptaron las dos cotas en Linux para la revisión `4154908`.
La evidencia y las limitaciones están en [validación Linux](validacion_linux.md).
El diagnóstico adicional con-ron se ejecuta por separado y todavía no tiene
veredicto. Los metadatos están preparados; la revisión humana y el registro
Palomar siguen pendientes.
