# Inventario de publicación

| Cota | Certificado | Prueba exportada | Pendiente de publicación |
|---|---|---|---|
| Inferior S ≥ 102476/78125 | certificados/inferior.json | C1aBounds.lower_bound, basada en P12.CotaInferiorFrontera | Comparación exhaustiva de PR, definición oficial, Comparator y revisión externa |
| Superior S ≤ 6110077422976451092894456531124224/4066161782433173400478183764081361 | certificados/superior.bin | C1aBounds.upper_bound, basada en P12.SuperiorEmpaquetada | definición oficial, Comparator y revisión externa |

El cierre de imports se exporta íntegro en MathlibLab. Las fechas y commits
del descubrimiento se documentan en PROVENANCE.md. SHA256SUMS congela las
fuentes y certificados del paquete. Los logs quedan fuera de esa lista
porque registran ejecuciones posteriores.

La preparación inicial contiene los teoremas de densidades del laboratorio.
Challenge, Comparator y formalization.yaml se prepararán al adaptar la
definición oficial y comprobar los esquemas vigentes. El paquete todavía
requiere completar esas tareas para un envío Palomar.
