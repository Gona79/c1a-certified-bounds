# Cotas certificadas para la constante de autoconvolución C1a

[![Lean](https://img.shields.io/badge/Lean-4.37.0--rc1-blue)](lean-toolchain)
[![Mathlib](https://img.shields.io/badge/Mathlib-31ce06ea-blue)](lake-manifest.json)
[![Licencia](https://img.shields.io/badge/licencia-MIT-green)](LICENSE)
[![Estado](https://img.shields.io/badge/estado-preparación_local-orange)](docs/revision.md)

Demostraciones en Lean 4, certificados exactos y procedimientos reproducibles
para dos cotas de autoconvolución de densidades no negativas de masa uno.
En soporte [0,1] se usa la constante C. La escala usual de C1a es S=2C.

| Resultado | Fracción exacta en S | Decimal dirigido |
|---|---:|---:|
| Inferior | 102476/78125 | 1.3116928 |
| Superior | 6110077422976451092894456531124224/4066161782433173400478183764081361 | 1.502664613438034, hacia arriba |

Las pruebas se exportan desde la clase `P11.IsAdmissible` del laboratorio.
Los enunciados públicos `C1aBounds.lower_bound` y `C1aBounds.upper_bound`
están en [Solution.lean](Solution.lean). El estado de la adaptación a la definición
oficial y la revisión externa se detalla en [docs/revision.md](docs/revision.md).

## Reproducir los resultados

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

El binario superior y el certificado inferior están incluidos. Los scripts
verifican hashes y las desigualdades exactas antes de compilar. El kernel de
Lean verifica las pruebas usando solo propext, Classical.choice y Quot.sound.
Las salidas reales de la nueva exportación se conservan en logs.

## Documentación

- [Demostración y alcance](docs/demostracion.md).
- [Reproducción y recursos](docs/reproduccion.md).
- [Procedencia, créditos y asistencia de IA](PROVENANCE.md).
- [Revisión y tareas de publicación](docs/revision.md).
- [Inventario de archivos originales](procedencia.json).

La construcción inferior y sus parámetros proceden del laboratorio de Gona79.
El perfil superior refina el certificado público de Will Kirschenman y conserva
los créditos del trabajo previo. La revisión externa sigue pendiente.
