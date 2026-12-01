# Preparación de publicación

Documentación y commits en español. Conservar las fuentes científicas y sus licencias.
La caché local se comparte por una unión .lake excluida de Git.
Los enunciados finales del paquete están en Solution.lean.
El puente a Constant1a.C1a está demostrado y auditado para ambas cotas.
Challenge.lean contiene únicamente las dos admisiones deliberadas del desafío.
Nunca importar Challenge desde Solution ni desde las pruebas.
formalization.yaml está completo y validado contra el esquema oficial fijado.
El workflow certificacion.yml ejecuta los controles Linux en un clon limpio del SHA.
Comparator, Lean y NanoDa aceptaron ambas cotas en el commit 4154908.
La evidencia y la interrupción posterior del runner están en logs/validacion_linux.json.
El workflow obligatorio cubre Lean/NanoDa; con-ron se ejecuta manualmente por separado.
No atribuir aceptación a con-ron: sigue sin dictamen tras el apagado del ejecutor.
La presentación a Palomar y la revisión externa siguen pendientes.
Comparator requiere Linux con bubblewrap; este equipo no tiene WSL instalado.
No cambiar metadatos de revisión, publicación o DOI sin evidencia efectiva.
El responsable debe autorizar los envíos públicos antes de ejecutarlos.
