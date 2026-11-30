# P12 — Reproducción externa y primer ensayo de mejora

Fecha de ejecución: 30 de noviembre de 2026.
Rama: `feat_P12_resolucion`. Normalización: `S = 2C`.

## Cota inferior

La demostración de Khalid obtiene una cota de energía `E` y cotas
`μ_lo ≤ μ ≤ μ_hi` y `V ≥ ‖ψ‖₂² − μ²` a partir de un núcleo, dos testigos y
sus datos racionales. Estos valores quedan fijos cuando cambia el umbral
`L` para el supremo de la autoconvolución. En la prueba final, el supuesto
`M < L` se contradice cuando

> `E − L − μ_hi > 0` y `(E − L − μ_hi)² − (L − 1)V > 0`.

Bajo la primera condición y con `V > 0`, el margen cuadrático decrece
estrictamente al aumentar `L`. Esto justifica buscar por bisección el mayor
umbral en la malla de millonésimas, con los mismos datos. [Demostración y
certificado de Khalid, revisión fijada](https://github.com/Aetheioai/c1a-lower-bound-13113/tree/79ce2f130d2cbbe7cc4c66fcc5420f49c82773d9).

| Umbral en S | Resultado del verificador racional |
|---:|---|
| 1.311300 | Reproduce el umbral publicado |
| **1.311326** | Todas las comprobaciones pasan. Margen cuadrático aproximado: 2.71552 × 10⁻⁷ |
| 1.311327 | Falla la comprobación del margen cuadrático con esos datos |

El umbral aceptado es `655663/500000` en S, equivalente a
`655663/1000000` en C. Es una mejora de 0.000026 respecto a la referencia
publicada de 1.3113. El certificado conserva el núcleo y los testigos de
Khalid. Un barrido de diez valores del coeficiente de cosh, entre 750 y 785
millonésimas, tampoco elevó el umbral aceptado en la malla de millonésimas.

Para transferir la desigualdad a la clase local, se trunca por arriba una
densidad L¹ admisible mediante `f_K = min(f,K)`. El truncado pertenece a L²,
su masa converge a uno y su autoconvolución está acotada casi en todas partes
por cualquier cota esencial `M` de la autoconvolución original. La convolución
del truncado es continua por continuidad de las traslaciones en L² y
Cauchy–Schwarz, de modo que satisface la cota en todo punto. Tras el cambio de
escala y la normalización por la masa del truncado, la desigualdad externa
da `M ≥ (L/2)(∫ f_K)²`. El límite da `C ≥ L/2`. La instancia Lean y una
revisión externa de la prueba y del umbral quedan pendientes.

## Cota superior

Se descargó el archivo de 262 144 alturas de Kirschenman y se comprobó su
SHA-256. El evaluador local recorrió los 524 287 coeficientes por
sustitución de Kronecker y volvió a sumar directamente el coeficiente
máximo. Reprodujo su índice 271 058 desde cero y la fracción
`24440309691768679463247675392/16264647129627086646956500225` para S.
El cálculo completo tomó unos 9.4 segundos en esta máquina. [Testigo y
formalización de referencia](https://github.com/willk30/optimization-certificates/tree/c1ead4cfdde623a57d3a60f8b8abe56337095927/c1a-upper).

Una corrida L-BFGS-B desde ese perfil, con suavizado log-sum-exp de
parámetro 10⁹ y tope de 50 evaluaciones, terminó tras 44 evaluaciones en
5.4 segundos sin bajar el máximo estimado por FFT. Una segunda prueba
buscó direcciones de masa cero en bloques, con 143 401 desplazamientos
a menos de 10⁻⁸ del máximo. Con ocho bloques obtuvo derivada objetivo
cero y la prueba de cinco pasos tampoco bajó el pico. La variante de
32 bloques agotó el límite de diez segundos del solver. El diagnóstico
se limita a estas direcciones y escalas. La cota superior comprobada
en esta etapa pertenece al testigo publicado.

## Reproducción

Usar el [JSON superior](https://github.com/willk30/optimization-certificates/blob/c1ead4cfdde623a57d3a60f8b8abe56337095927/c1a-upper/results/witness_262144_v3.json)
y el [verificador inferior](https://github.com/Aetheioai/c1a-lower-bound-13113/blob/79ce2f130d2cbbe7cc4c66fcc5420f49c82773d9/scripts/verify_c1a_13113.py).
El programa verifica la identidad de ambos archivos antes de usarlos.

```powershell
python -B c_prototipado/experimentos/P12/reproducir_frontera.py superior RUTA_AL_JSON
python -B c_prototipado/experimentos/P12/reproducir_frontera.py inferior RUTA_AL_VERIFICADOR
```

## Decisión para la siguiente etapa

Un barrido posterior en aritmética racional fijó los 19 sombreros y los dos
testigos y probó 141 valores del coeficiente de cosh entre 0.000750 y 0.000785
con paso 0.00000025. En la malla de milmillonésimas, el coeficiente original
certifica `S ≥ 1.311326049`. El mejor umbral del barrido fue
`S ≥ 1.311326050`, confirmado con el verificador original al usar
`c = 3091/4000000`. Con ese coeficiente falla el cierre en 1.311326051.
El ajuste añadió una sola milmillonésima frente al mismo certificado
evaluado a igual precisión.

La formalización inferior empieza por un lema de cierre general que reciba
la cota de energía y las cotas de media y varianza. A continuación se
demuestran el puente de truncación y los lemas de los dos testigos.
Para mejorar el número, el siguiente ensayo cambia una anchura del núcleo
y recalcula los testigos. Se compara el umbral exacto resultante con
1.311326050 antes de ampliar la familia.

El testigo superior contiene 968 tramos contiguos de altura cero. Los
cuatro mayores comienzan en los índices 13 566, 116 540, 36 245 y 47 227,
contando desde cero. El siguiente ensayo libera una pequeña franja en un
borde de cada hueco y retira la misma masa de la zona vecina. Se dedica
a cada variante el mismo presupuesto de refinamiento y se compara con
el perfil original. Toda mejora se verifica en todos los desplazamientos
con aritmética entera. La comparación externa deberá actualizarse al
evaluar cualquier nuevo candidato. [Registro de C1a](https://teorth.github.io/optimizationproblems/constants/1a.html).

## Ensayo de soporte y cierre algebraico en Lean

Cada variante depositó masa en las primeras 64 celdas del hueco y la
retiró proporcionalmente de las últimas 64 celdas positivas anteriores.
La masa trasladada fue a lo sumo 10⁻⁷ de la masa total y a lo sumo el 5 %
de la masa donante. Se aplicaron 24 evaluaciones L-BFGS-B a cada
perfil, incluido el control, con el mismo suavizado de 10⁹.

| Inicio del hueco | Masa transferida | Mejor S estimada por FFT |
|---:|---:|---:|
| Control | 0 | 1.5026646134393593 |
| 13 566 | 10⁻⁷ | 1.5026655494847727 |
| 116 540 | 10⁻⁷ | 1.5026651426909936 |
| 36 245 | 10⁻⁷ | 1.5026662394370300 |
| 47 227 | 7.83 × 10⁻⁸ | 1.5026656076197935 |

Las cuatro variantes quedaron por encima del control. El testigo publicado
conserva su puntuación exacta. Un siguiente ensayo de soporte puede escoger
las franjas donantes y receptoras según su respuesta sobre los desplazamientos
cercanos al máximo y evaluar la dirección propuesta sobre todos los lags.

```powershell
python -B -W error c_prototipado/experimentos/P12/ensayar_soporte.py RUTA_AL_JSON
```

`P12.CierreEnergia.lower_bound_of_energy` demuestra en Lean el cierre
algebraico para un umbral real general. Usa una cota superior de la
varianza `W ≤ V` y los márgenes de energía para concluir `L ≤ M`.
La prueba depende de `propext`, `Classical.choice` y `Quot.sound`.
La instancia universal requiere aún demostrar que los testigos y la
autoconvolución satisfacen sus hipótesis analíticas y conectar los datos
racionales. El inventario de auditoría de la integración anterior
corresponde a su commit histórico.

## Mejoras comprobadas sobre las dos referencias

La consulta del registro del 30 de noviembre de 2026 encontró como
referencias `S ≥ 1.3113` para la cota inferior y
`S ≤ 1.502664613439360` (redondeada hacia arriba) para la superior. Ambas entradas llevan
la marca de revisión independiente pendiente. [Registro de C1a](https://teorth.github.io/optimizationproblems/constants/1a.html).

| Extremo | Cota nueva en S | Mejora frente a la referencia |
|---|---:|---:|
| Inferior | **3278369/2500000 = 1.3113476** | 0.0000476 |
| Superior | **6110077422976451092894456531124224/4066161782433173400478183764081361** | ≈1.32600023 × 10⁻¹² |

**Inferior.** Se ensayaron la combinación original de 19 anchuras y ocho
cambios individuales. Para cada combinación se optimizaron los pesos y
el coeficiente de cosh con hasta 18 iteraciones SLSQP. Para recalcular los
testigos se resolvieron los sistemas de potenciales para el vector
constante y para cosh sobre la malla de 513 nudos. Ganó el cambio
de 384/2048 a 392/2048. Se racionalizaron los pesos y los
testigos y se verificaron de nuevo los 513 nudos, los signos de Schur,
las cotas de integrales y las dos desigualdades de cierre con el
verificador fijado de Khalid. El margen cuadrático fue positivo, de
aproximadamente 9.98 × 10⁻⁸. El certificado permite aplicar la
demostración paramétrica de la sección de cierre y la transferencia a
L¹ descrita arriba. En la escala local da `C ≥ 0.6556738`. [Demostración
y verificador originales](https://github.com/Aetheioai/c1a-lower-bound-13113/tree/79ce2f130d2cbbe7cc4c66fcc5420f49c82773d9).

**Superior.** Se combinaron 16 direcciones hacia bordes de huecos y
16 direcciones de redistribución en bloques. Se resolvió un problema
lineal para minimizar el mayor de los picos linealizados, comenzando
con 512 desplazamientos. Al detectar una violación se incorporaron
hasta 64 desplazamientos adicionales. Se ensayaron pasos relativos
de 10⁻⁹, 10⁻⁸ y 10⁻⁷, con hasta nueve resoluciones por paso. El mejor
candidato se redondeó a alturas enteras. La comprobación exacta evaluó
los 524 287 coeficientes y volvió a sumar el máximo, en el índice
329 942 desde cero. La corrección se guarda como un vector entero
comprimido. La reconstrucción en cada celda es 100 por la altura de
referencia más su corrección. [Testigo de partida](https://github.com/willk30/optimization-certificates/tree/c1ead4cfdde623a57d3a60f8b8abe56337095927/c1a-upper).

Los dos certificados pasan localmente. La revisión externa de las mejoras
y su formalización completa en Lean quedan pendientes.

```powershell
$experimentos = 'c_prototipado/experimentos/P12'
python -B -W error "$experimentos/reproducir_frontera.py" inferior RUTA_AL_VERIFICADOR --candidato "$experimentos/datos/frontera_inferior_13113476.json"
python -B -W error "$experimentos/reproducir_frontera.py" superior RUTA_AL_JSON --candidato "$experimentos/datos/frontera_superior_delta.json.gz"
```
