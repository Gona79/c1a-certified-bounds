# Estado de revisión y publicación

- Certificados exactos y demostraciones del laboratorio congelados en esta exportación.
- Reproducción exacta de ambos certificados en el paquete local completada.
- `lake build` completado, incluidas las dos pruebas públicas de `Solution.lean`.
- `Solution.lean` sin advertencias y auditoría de axiomas estándar completadas.
  Las salidas se conservan en `logs/build_puente.log`, `logs/solution_puente.log` y `logs/axiomas.json`.
- La auditoría inferior con series hiperbólicas independientes y la comparación
  superior NTT/CRT contra todos los coeficientes de Kronecker completadas.
- Cuatro controles inferiores sobre anchura, masa, testigo y umbral rechazados.
- Cinco controles superiores sobre altura negativa, perfil vacío, masa, pico y datos alterados rechazados.
- Revisión independiente externa y reproducción por otra persona pendientes.
- Puente con la definición oficial `Constant1a.C1a` completado para ambas cotas.
- Dos teoremas oficiales compilados sin advertencias y con los tres axiomas estándar.
- `Challenge.lean` independiente y configuración `comparator.json` preparados.
- Comparator aceptó ambos teoremas con Lean y NanoDa en Linux, en la revisión
  4154908628474d2014d913cd636b95636c336b87. Evidencia en logs/validacion_linux.json.
- El ejecutor se apagó durante con-ron después de ese éxito; con-ron sigue sin dictamen.
  Se separó su ejecución manual para conservar por separado los estados de cada control.
- Preflight local de fuentes y hashes completado; preflight oficial de Palomar pendiente.
- formalization.yaml completado y validado contra el esquema oficial fijado.
- GitHub Actions completado en verde para el commit 73cc167; evidencia en
  logs/validacion_linux.json.
- Registro Palomar y revisión externa pendientes.
- Repositorio inicial publicado en GitHub en el commit b928f61.
- Puente y metadatos presentados en el PR #1; release, DOI y presentación a Tao pendientes.

La comparación bibliográfica del 30 de noviembre de 2026 usa como referencia
inferior 1.3115 reportada por Akhtyamov y como superior la fracción de Kirschenman
documentada en README. El catálogo y los PR deben revisarse al enviar.
La consulta posterior examinó los 18 PR abiertos y sus archivos completos;
la evidencia fechada está en comparacion_frontera.md y consulta_frontera.json.
La comparación debe actualizarse antes del envío externo.

https://teorth.github.io/optimizationproblems/constants/1a.html
https://github.com/teorth/optimizationproblems/pulls
https://github.com/teorth/optimizationproblems/issues/453
https://github.com/teorth/optimizationproblems/issues/482
https://palomar-registry.org/how-to-submit
