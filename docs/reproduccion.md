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
obtener las dependencias con Lake. La reproducción desde un clon con caché
descargada de cero queda pendiente hasta registrar una ejecución específica.

Los tiempos y resultados de este paquete se guardan en logs. La prueba superior
puede consumir varios GB de memoria y varios minutos. Las mediciones anteriores
del laboratorio están en docs/validacion_laboratorio.md.
