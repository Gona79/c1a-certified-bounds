# Cotas certificadas para la constante de autoconvolución C1a

[![Lean](https://img.shields.io/badge/Lean-4.37.0--rc1-blue)](lean-toolchain)
[![Mathlib](https://img.shields.io/badge/Mathlib-31ce06ea-blue)](lake-manifest.json)
[![Licencias](https://img.shields.io/badge/licencias-MIT_y_Apache--2.0-green)](THIRD_PARTY_NOTICES.md)
[![CI](https://github.com/Gona79/c1a-certified-bounds/actions/workflows/certificacion.yml/badge.svg?branch=main)](https://github.com/Gona79/c1a-certified-bounds/actions/workflows/certificacion.yml)
[![Estado](https://img.shields.io/badge/estado-Lean_y_NanoDa_verificados-blue)](docs/revision.md)

Demostraciones en Lean 4, certificados exactos y procedimientos reproducibles
para dos cotas de autoconvolución de densidades no negativas de masa uno.
En soporte [0,1] se usa la constante C. La escala usual de C1a es S=2C.

| Resultado | Fracción exacta en S | Decimal dirigido |
|---|---:|---:|
| Inferior | 102476/78125 | 1.3116928 |
| Superior | 6110077422976451092894456531124224/4066161782433173400478183764081361 | 1.502664613438034, hacia arriba |

Las pruebas parten de la clase `P11.IsAdmissible` del laboratorio y se conectan
formalmente con la definición oficial de C1a.
Los enunciados públicos `C1aBounds.lower_bound` y `C1aBounds.upper_bound`
están en [Solution.lean](Solution.lean) y demuestran las cotas directamente
sobre `Constant1a.C1a`. El [puente formal](docs/puente_oficial.md) documenta la
definición fijada y sus hipótesis. Comparator aceptó ambas cotas con Lean y NanoDa
en Linux. La [evidencia](logs/validacion_linux.json) distingue ese éxito del apagado
posterior durante con-ron. El registro Palomar y la revisión humana externa siguen
pendientes.

## Reproducir los resultados

```powershell
python -m pip install -r requirements.txt -r requirements-validacion.txt
python verificacion/validar_metadatos.py
python verificacion/verificar_definicion_oficial.py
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
- [Puente con la definición oficial](docs/puente_oficial.md).
- [Validación Linux y metadatos](docs/validacion_linux.md).
- [Comparación fechada de cotas y PR abiertos](docs/comparacion_frontera.md).
- [Reproducción y recursos](docs/reproduccion.md).
- [Procedencia, créditos y asistencia de IA](PROVENANCE.md).
- [Revisión y tareas de publicación](docs/revision.md).
- [Inventario de archivos originales](procedencia.json).

La construcción inferior y sus parámetros proceden del laboratorio de Gona79.
El perfil superior refina el certificado público de Will Kirschenman y conserva
los créditos del trabajo previo. La definición oficial reproducida conserva su licencia Apache-2.0.
La revisión externa sigue pendiente.
