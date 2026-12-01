# Procedencia

La exportación parte del laboratorio leanBasico en el commit `5a2d34d9097ac9cd7c4382c65a718300d07e11d9`.
El inventario `procedencia.json` registra cada archivo y su hash original.
Se conservaron los nombres MathlibLab y P12 para facilitar la comparación de las pruebas.

La cota inferior procede del commit `48a070e307833c6dce02abef2de1228cd5bed090`,
con fecha de autor 2026-11-30T18:38:10-03:00. El certificado de 59 núcleos
y 4097 nudos fue construido en el laboratorio. La arquitectura de dos testigos,
Gram y Schur se apoya en trabajos anteriores de Akhtyamov y Khalid.

El delta superior procede de `29b6bfa24cbeae7de8a52f0547b582b6bb20b647`,
con fecha de autor 2026-11-30T00:52:46-03:00. Refina las alturas publicadas
por Will Kirschenman en `c1ead4cfdde623a57d3a60f8b8abe56337095927`.
`MathlibLab/P12/Kronecker.lean` adapta su código MIT, con su aviso de autoría.
El binario final se distribuye para comprobar la cota sin descargar aquel testigo.
Su delta se conserva como evidencia de la modificación realizada.

Las fuentes exportadas se mantienen íntegras. En `C1aBounds/Superior.lean`
se añadió la cabecera `module`, la exportación pública y una ruta local al binario.
El lector del binario se marcó `meta` para el sistema de módulos y los límites
de recursos se aplicaron por declaración. Estas adaptaciones afectan a la
elaboración y sus recursos; se conservan las comprobaciones `decide +kernel`.
El entero empaquetado se declaró `noncomputable` para evitar convertirlo
en código C durante `lake build`; sus desigualdades siguen probándose en el kernel.
El resto de las pruebas se conserva byte por byte. `Solution.lean` aporta
los enunciados sobre `Constant1a.C1a`; los enunciados locales previos se conservan
con los prefijos `normalized_`. El puente nuevo está descrito en docs/puente_oficial.md.
Superior agrega un teorema L² que reutiliza sus cuatro comprobaciones reflexivas.
Los 21 módulos originales MathlibLab y los certificados permanecen byte por byte.
La definición oficial se reproduce bajo Apache-2.0 desde la revisión fijada en
docs/fuente_oficial.json; no se copiaron demostraciones externas para este puente.

Responsable y cuenta de publicación declarada por el proyecto original, Gona79.
La investigación y formalización contaron con asistencia de IA mediante Codex
y Antigravity. La revisión matemática independiente externa sigue pendiente.
Las fechas de autor son evidencia del historial Git, no fechas de publicación.

## Fuentes

- https://github.com/willk30/optimization-certificates/tree/c1ead4cfdde623a57d3a60f8b8abe56337095927/c1a-upper
- https://github.com/akhtyamovpavel/c1a-lower-bound-lean4
- https://github.com/Aetheioai/c1a-lower-bound-13113

## Serialización por bloques

Tras la ejecución Linux inicial cancelada al alcanzar dos horas, el término natural
superior se representa como bloques de hasta 4096 bytes, unidos por sumas y
`Nat.shiftLeft`. El binario, las alturas, la masa, el pico y las cuatro comprobaciones
`decide +kernel` se conservan. La compilación completa de esa representación pasó
localmente en 230 segundos (`logs/build_bloques_4096.log`). El cambio evita pedir al
exportador una única conversión decimal de aproximadamente 29 millones de bits.
No agrega axiomas ni sustituye las comprobaciones por resultados de Python.
