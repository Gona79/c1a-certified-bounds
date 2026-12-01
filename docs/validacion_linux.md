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

`verificacion/comprobar_palomar.sh` ejecuta Comparator con Lean y NanoDa obligatorios,
sin desactivar el aislamiento. Un segundo paso intenta con-ron sobre una exportación
adicional de los mismos teoremas, con red deshabilitada y sistema de archivos de solo
lectura. Siguiendo la política de Palomar, un límite de soporte o combustible conocido
se registra como `declined`, nunca como aceptación. Un rechazo, resultado ambiguo o
error desconocido bloquea el control. El informe queda en `logs/conron.json`.
Los dos teoremas anunciados se cotejan con Challenge. Las dos admisiones deliberadas
del desafío no pertenecen a la solución probada.

El trabajo completo tiene un máximo de 55 minutos y Comparator tiene un plazo
propio de 30 minutos. La caché y el control adicional tienen límites separados.
Cada 30 segundos se publican proceso, tiempo de CPU y memoria; las etapas de
Comparator se muestran con salida de terminal sin retener su progreso en un buffer. Una descarga, un límite de recursos o un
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

La [ejecución inicial](https://github.com/Gona79/c1a-certified-bounds/actions/runs/46557887738)
validó metadatos, certificados y controles negativos y compiló Solution, pero fue
cancelada a las dos horas sin dictamen de Comparator. La nueva representación en
bloques y los diagnósticos se validan antes de relanzar; no se reutiliza aquella
cancelación como prueba de aceptación.
No se declara todavía una aceptación de Comparator, registro Palomar, revisión
humana externa ni DOI para esta versión.

Fuentes operativas:

- https://palomar-registry.org/how-to-submit
- https://github.com/PalomarRegistry/PalomarTemplate
- https://github.com/mathlib-initiative/formalization.yaml

La distinción entre Lean/NanoDa obligatorios y con-ron informativo está descrita en
https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md.

## Corrección posterior al límite de dos horas

La representación por bloques de hasta 4096 bytes compiló las pruebas completas
localmente en 230 segundos y permitió completar la exportación de ambos teoremas
antes de 100 segundos, según muestreo cada cinco segundos. El archivo completo
ocupó 307359853 bytes; su hash está en `logs/exportacion_bloques.json`.
Estos resultados justifican relanzar la ejecución Linux; no sustituyen su dictamen.

## Paralelismo de NanoDa

La configuración temporal conserva la exportación y los axiomas generados por
Comparator. `nanoda_un_hilo.py` modifica únicamente `num_threads` a 1 y transmite
sin reinterpretar el código de salida del ejecutable `nanoda_bin` del toolchain.
No implementa otro kernel ni omite declaraciones. El proceso sigue dentro del
sandbox de Comparator; la configuración temporal se crea en su `/tmp` aislado.
La elección busca evitar que la comprobación paralela agote la memoria del ejecutor.

En el diagnóstico local de cuatro minutos con un hilo se observaron como máximo
3477938176 bytes de RSS. El diagnóstico se detuvo por su límite prefijado sin
alcanzar un dictamen; no se registra como aceptación ni como rechazo. La ejecución
Linux debe comprobar el resultado completo. La traza previa con cuatro hilos había
alcanzado aproximadamente 12 GiB en NanoDa.
