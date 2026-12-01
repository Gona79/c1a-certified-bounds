# Validación reproducible en Linux

El workflow `.github/workflows/certificacion.yml` ejecuta dos trabajos independientes
sobre el SHA de GitHub, sin publicar resultados en Tao, Palomar o Zenodo.
Las acciones externas se fijan a commits completos.

## Metadatos y certificados

Se usa Python 3.13 y las dependencias fijadas en `requirements.txt` y
`requirements-validacion.txt`. `validar_metadatos.py` valida formalization.yaml
contra el esquema v0.4 fijado por URL, commit y SHA-256 en
`verificacion/esquema_metadatos.json`, y aplica controles semánticos locales.
Esto no sustituye el preflight ni la evaluación editorial de Palomar.

Se verifican la fidelidad de la definición oficial, los hashes, la conservación de
fuentes originales y los límites de los módulos. Después se ejecutan los dos
verificadores inferiores, Kronecker, NTT/CRT y los nueve controles negativos.
Las salidas se conservan como artefactos asociados al SHA.

## Comparator y núcleos independientes

El segundo trabajo instala el toolchain fijado y bubblewrap. Usa un ejecutor Linux
desechable con memoria de intercambio adicional; no modifica el equipo del responsable.
Se crea otro clon Git del SHA exacto, inicialmente sin `.lake`. Solo entonces se
obtiene la caché de las dependencias fijadas, siguiendo el procedimiento del starter
oficial. Los artefactos del laboratorio Windows no se copian.

`verificacion/comprobar_palomar.sh` configura temporalmente NanoDa y con-ron,
los ejecutables del mismo toolchain, y ejecuta Comparator sin desactivar su aislamiento.
Los dos teoremas anunciados se cotejan con Challenge. Las dos admisiones deliberadas
del desafío no pertenecen a la solución probada.

El timeout de Comparator es de 120 minutos. Una descarga, un límite de recursos o un
fallo de infraestructura no se registra como prueba aceptada ni como refutación.
El log completo se conserva incluso si falla el trabajo.

## Ejecución manual en un equipo Linux

Desde un clon nuevo del commit que se desea comprobar, con elan y bubblewrap instalados:

```bash
python3 -m pip install -r requirements.txt -r requirements-validacion.txt
python3 verificacion/validar_metadatos.py
python3 verificacion/verificar_definicion_oficial.py --fetch
python3 verificacion/preflight.py
bash verificacion/comprobar_palomar.sh
```

## Estado

Configuración y metadatos preparados y comprobados localmente. El resultado de la
primera ejecución Linux se registrará mediante su URL, SHA, trabajos y artefactos.
No se declara todavía una aceptación de Comparator, registro Palomar, revisión
humana externa ni DOI para esta versión.

Fuentes operativas:

- https://palomar-registry.org/how-to-submit
- https://github.com/PalomarRegistry/PalomarTemplate
- https://github.com/mathlib-initiative/formalization.yaml
