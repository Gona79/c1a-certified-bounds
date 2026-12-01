# Comparación fechada para la presentación

Consulta: 30 de noviembre de 2026. Los commits, archivos y PR revisados están en
[consulta_frontera.json](consulta_frontera.json).

| Cota | Referencia consultada | Resultado del paquete | Mejora estricta |
|---|---|---|---|
| Inferior | 13115/10000 = 1.3115, anunciada por Akhtyamov | 102476/78125 = 1.3116928 | 241/1250000 = 0.0001928 |
| Superior | 24440309691768679463247675392/16264647129627086646956500225 | 6110077422976451092894456531124224/4066161782433173400478183764081361 | Aproximadamente 1.32600022881788850476596142296923046942833429989870191324342E-12 |

Las diferencias se calcularon con fracciones exactas, sin decidir el signo por
redondeos decimales. La cifra superior 1.502664613438034 se redondea hacia arriba.
La reproducción del paquete no constituye reproducción del certificado inferior
anunciado por Akhtyamov; aquí se compara el valor declarado por su autor.

Se consultaron los 18 PR abiertos y sus listas completas de archivos, cada una en
una página de menos de 100 elementos. Solo el [PR #479](https://github.com/teorth/optimizationproblems/pull/479)
modifica constants/1a.md: acredita el registro Palomar de la cota anterior de
Kirschenman y solicita retirar su asterisco. No anuncia otra cota numérica.
Una contribución posterior debe preservar sus créditos y su estado de verificación.

Esta consulta no garantiza ausencia de anuncios fuera de esas fuentes. Debe
actualizarse al enviar. Las cotas del paquete mejoran los valores consultados;
la aceptación por el catálogo y la revisión externa se declaran por separado.
