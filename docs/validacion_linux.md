# Validación reproducible en Linux

## Resultados obtenidos

Comparator aceptó los dos teoremas oficiales de `Solution.lean` con NanoDa y con
el kernel de Lean en la revisión `4154908628474d2014d913cd636b95636c336b87`.
La [ejecución 46655764729](https://github.com/Gona79/c1a-certified-bounds/actions/runs/46655764729)
registró aceptación de NanoDa a las 13:42:11 UTC y de Lean a las 13:47:13 UTC del
1 de diciembre de 2026. El paso obligatorio terminó con código 0.

Después, a las 13:52:46 UTC, el ejecutor recibió una señal de apagado durante
el diagnóstico adicional de con-ron. El job completo terminó en fallo; no se
oculta ese estado ni se atribuye aceptación a con-ron. Los dictámenes, la revisión,
el hash de exportación y el fallo posterior se conservan en
`logs/validacion_linux.json` y `logs/comparator_linux_aceptado.log`.

Estos controles no constituyen registro Palomar, evaluación editorial favorable,
revisión humana externa ni DOI. Esas etapas siguen pendientes.

## Workflow obligatorio

`.github/workflows/certificacion.yml` ejecuta dos trabajos independientes sobre
el SHA exacto: metadatos y certificados; Comparator con Lean y NanoDa.
Las acciones externas se fijan a commits completos.

El primer trabajo usa Python 3.13 y dependencias fijadas en requirements.txt y
requirements-validacion.txt. Valida formalization.yaml contra el esquema v0.4
fijado por commit y SHA-256 en verificacion/esquema_metadatos.json, comprueba
fuentes y hashes y ejecuta los verificadores exactos y nueve controles negativos.
La validación del esquema no sustituye el preflight oficial de Palomar.

El segundo instala el toolchain fijado y bubblewrap en un ejecutor desechable.
Crea un clon Git del SHA exacto, inicialmente sin `.lake`, y solo entonces obtiene
la caché de las dependencias fijadas. No copia artefactos del laboratorio Windows.
El proyecto y la prueba se evalúan en el sandbox de Comparator.

El workflow completo tiene un máximo de 45 minutos. La descarga de caché tiene
un límite de 10 minutos y Comparator uno de 30. Cada 30 segundos se publican
proceso, tiempo de CPU y memoria; una terminal virtual permite mostrar las etapas
sin retener los mensajes de progreso. Los logs se conservan incluso si falla.

Challenge solo importa Mathlib y contiene dos admisiones deliberadas de los
enunciados. Solution no importa Challenge. Las pruebas finales solo admiten
propext, Classical.choice y Quot.sound.

## Exportación por bloques y recursos

La ejecución inicial 46557887738 fue cancelada al alcanzar dos horas sin dictamen
de Comparator. La representación superior se cambió a bloques de hasta 4096 bytes,
unidos por sumas y Nat.shiftLeft. Se conservan binario, alturas, masa, pico y
cuatro comprobaciones decide +kernel. La compilación completa pasó en 230 segundos.
La exportación terminó antes de 100 segundos por muestreo cada cinco segundos,
con 307359853 bytes; el hash está en logs/exportacion_bloques.json.
La exportación Linux coincide con ese mismo hash.

NanoDa se ejecuta con un hilo. El wrapper nanoda_un_hilo.py cambia únicamente
num_threads, conserva la exportación y los axiomas de la configuración generada
por Comparator y transmite el código de salida real del binario del toolchain.
No implementa otro kernel ni omite declaraciones. La configuración temporal se
crea en el /tmp aislado del sandbox. El diagnóstico local previo fue detenido
por un límite de cuatro minutos sin dictamen; no se usa como aceptación.

## Con-ron separado

`.github/workflows/conron.yml` es manual y recibe un SHA completo de 40 caracteres.
Reconstruye el snapshot y ejecuta el diagnóstico adicional sin red y con archivos
de solo lectura, límite de ocho minutos para el checker y 8 GiB de espacio virtual.
Los límites de memoria protegen el ejecutor; no convierten una interrupción en éxito.

El informe distingue accepted, declined, rejected y error. Solo acepta como declined
los límites de soporte o combustible reconocidos por la política de Palomar;
rechazos, resultados ambiguos, errores desconocidos y timeouts bloquean ese control.
La falta de dictamen nunca se publica como aceptación. La separación evita que
una interrupción adicional borre el estado de los controles obligatorios.
Palomar ejecutará sus propias comprobaciones y su propio diagnóstico adicional.

## Reproducción manual

Desde un clon nuevo en Linux, con elan y bubblewrap disponibles:

```bash
python3 -m pip install -r requirements.txt -r requirements-validacion.txt
python3 verificacion/validar_metadatos.py
python3 verificacion/verificar_definicion_oficial.py --fetch
python3 verificacion/preflight.py
bash verificacion/comprobar_palomar.sh
```

Fuentes operativas:

- https://palomar-registry.org/how-to-submit
- https://github.com/PalomarRegistry/PalomarTemplate
- https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md
- https://github.com/mathlib-initiative/formalization.yaml

## Ejecución completa aprobada

La ejecución 46665242995 del commit 73cc167 terminó completamente en verde.
NanoDa aceptó a las 14:29:07 UTC y Lean a las 14:34:08 UTC del 1 de diciembre
de 2026. Metadatos y certificados exactos también pasaron. La evidencia está
en logs/validacion_linux.json y logs/comparator_linux_verde.log. El registro
anterior se conserva en logs/validacion_linux_anterior.json. No se ejecutó
con-ron en este workflow ni se le atribuye aceptación.
