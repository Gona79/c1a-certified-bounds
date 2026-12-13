# C1a — Cómo llegó la cota inferior de 1.30 a 1.40 y qué significa para esta línea

- **Fecha:** 2026-12-13 · **Versión:** 0.11.0 (etapa de investigación) · **Proyecto:** Gona79 / investigación asistida por IA
- **Estado:** informe de lectura y comparación. No es una cota nueva, no reproduce los certificados ajenos y no contactó a los autores.
- **Fuentes leídas:** catálogo de Tao para la constante 1a (copia del 12/12/2026), los README de los cuatro commits de `akhtyamovpavel/c1a-lower-bound-lean4` citados en el catálogo y el README y el manuscrito `paper/c1a_lower_bound.tex` de `Asmeroth/c1a-lower-bound-sdp-bnb` (commit `850be92`). No se leyó el código Lean de Akhtyamov línea por línea: lo que se dice de su estructura interna viene de sus README.

Convención: en este informe la normalización es la de esos trabajos. Sea $h\ge0$ con soporte en $[-1/4,1/4]$, $\int h=1$ y $\Omega=\sup_{|t|\le1/2}(h*h)(t)$. Entonces $C_{1a}=\inf\Omega$, que coincide con $C^*$ de las notas propias.

## 1. Resumen

1. La subida de 1.30 a 1.40 tiene **dos etapas de naturaleza distinta**. 1.30 y 1.31 (Akh2026a, b) son la familia clásica de núcleos (Matolcsi–Vinuesa): se aparea $h*h$ con un núcleo positivo y se cierra con Cauchy–Schwarz y Schur. Es la misma familia que la cota propia 1.3116928 (59 núcleos triangulares, Gram y Schur) y que Kha2026 (1.3113*). Esa familia se satura cerca de 1.31.
2. El salto lo da otra formulación: **relajación cónica en momentos de Fourier más ramificación en pocos modos bajos**. La introdujo Asmeroth (1.36029, 1/12, sin Lean) y Akhtyamov la reforzó y la formalizó en Lean (1.38 el 9/12 y 1.40* el 12/12).
3. La jerarquía propia $h_d^+$ usa la misma idea general (momentos, SDP, ramificación con McCormick), pero en **momentos de potencias de grado ≤ 8**. Ahí está la diferencia que explica 1.20 contra 1.40 (sección 4).
4. Una reimplementación propia y chica de la relajación de Asmeroth (sección 5) da **1.2289 en la raíz con K=8 sin ramificar**, ya por encima de $h_8^+>1.20$, y **1.2800072 con K=24**, igual al valor 1.280007 que reporta su manuscrito. Es numérico, no certificado.
5. Recomendación para la v0.11.0: congelar Wall, beta, productos q y el aumento de grado en momentos de potencias. Migrar a momentos de Fourier y apostar primero a lo que esta línea hace mejor: **verificación independiente** (auditar Akh2026d, que está pendiente en Palomar, y el puente al continuo del superior de Du). Competir por el récord queda como línea secundaria.

## 2. Frontera inferior al 12–13/12/2026 (catálogo de Tao)

| Cota | Clave | Fecha | Método | Verificación |
|---:|---|---|---|---|
| 1.2748 | MV2009 | 2009 | Núcleo / dual de Fourier | Prueba humana |
| 1.28 | CS2017 | 2017 | Reducción escalonada y enumeración | Humana + cómputo |
| 1.2802 | IX2026 | 2026 | Desigualdades analíticas | Preprint |
| 1.292* | PBV2026 | 2026 | Núcleo arcoseno multiescala | Parcial |
| 1.30 | Akh2026a | nov. 2026 | 5 carpas Bochner-admisibles + Fejér–Riesz | Lean 4, Palomar v1 |
| 1.31 | Akh2026b | nov. 2026 | 9 carpas + testigo $\cosh(16t)$ + Schur 2×2 | Lean 4, Palomar v2 |
| 1.3113* | Kha2026 | 2026 | 19 carpas (marco de Akhtyamov) | Python `Fraction`, sin replay |
| 1.36028952297 | Asm2026 | 1/12/2026 | SDP de momentos de Fourier + B&B en 7 senos (1078 hojas) | C++, mpmath.iv, Arb; replay independiente (Kir2026r, 2/12); sin Lean |
| 1.38 | Akh2026c | 9/12/2026 | SDP de Fourier con multiplicadores Putinar/Schmüdgen en dos grillas + B&B 6D (154 hojas) | Lean 4, Palomar v3 |
| **1.40*** | Akh2026d | 12/12/2026 | "Master3Body V2": SDP de Fourier acoplado + 23 cotas OBBT globales + B&B 6D (118 hojas) | Lean 4 con CI aprobado; Palomar v4 **pendiente** |

El README de Asmeroth cita además 1.337 de Tomar (nov. 2026, ramificación espacial en masas de celdas), que no figura en el catálogo. Superior: 1.502664613334430* (Du2026-1a, 8 388 608 celdas; el asterisco sigue porque falta el puente al continuo).

La cota propia 1.3116928 está por encima de 1.31 y de 1.3113*, pero quedó por debajo de 1.36 desde el 1/12.

## 3. El camino de Akhtyamov, etapa por etapa

### 3.1 1.30 y 1.31: núcleos (misma familia que la cota propia)

- **1.30:** mezcla de 5 carpas con anchos $\{1/8,1/16,1/32,1/90,1/240\}$ y pesos racionales. Suavizado simétrico, desigualdad de Bessel, Cauchy–Schwarz ponderado sobre 66 modos coseno y una "desigualdad maestra" cuadrática. Las cotas inferiores de $\operatorname{sinc}^2$ y el mínimo del polinomio coseno ($m_G\ge 0.999675$) se certifican con una suma de cuadrados entera de Fejér–Riesz, todo dentro del kernel de Lean con `decide +kernel`.
- **1.31:** mezcla de 9 carpas y un segundo testigo en espacio físico, $\psi=K_1-c\,\mathbf 1_{[-1/2,1/2]}\cosh(16t)$. Se combinan los dos testigos con Bessel y un complemento de Schur 2×2. Las tablas de potencial se verifican en una grilla de 256 nudos.

Mismo esquema que la cota propia: un número fijo de funciones de prueba y una desigualdad cuadrática. Agregar núcleos rinde cada vez menos (19 carpas de Kha2026 dan 1.3113; 59 triangulares propios, 1.3117).

### 3.2 El cambio de formulación (Asmeroth, 1/12)

Las incógnitas pasan a ser los momentos de Fourier de $h$ en el círculo de período 1:
$a_k=\int h\cos(2\pi kx)$, $b_k=\int h\sin(2\pi kx)$, $1\le k\le K$ con $K\in\{16,20\}$. Como $g=h*h$ tiene $\hat g(k)=\hat h(k)^2$, todas las restricciones se escriben en $(a,b)$ y en variables levantadas $u_k\approx a_k^2$, $z_k\approx b_k^2$, $w_k\approx a_kb_k$, $v_k\approx|\hat h(k)|^4$:

1. **Bochner para $g$:** $0\le g\le\Omega$ en $[-1/2,1/2]$ implica $T_g\succeq0$ y $\Omega I-T_g\succeq0$, con $T_g$ la Toeplitz hermítica $(K+1)\times(K+1)$ de $\hat g$. Esta es la restricción central: impone el techo $\Omega$ en todas las frecuencias hasta $K$ a la vez.
2. **Parseval:** $\Omega\ge 1+2\sum_k v_k$, porque $\int g^2\le\Omega\int g$.
3. **Localización de $h$:** $T_h\succeq0$ y $T_\nu\succeq0$ para $\nu=\cos(2\pi x)h$, que es $\ge0$ porque el soporte ocupa medio período.
4. **Envolventes por celdas:** masas $p_j$ en $d$ celdas y extremos exactos de seno y coseno en cada celda acotan $a$ y $b$ en términos de $p$.
5. **Bloques de rango uno relajados:** $\begin{pmatrix}1&a_k&b_k\\a_k&u_k&w_k\\b_k&w_k&z_k\end{pmatrix}\succeq0$, un cono de Lorentz para $v_k\ge(u_k+z_k)^2$, la matriz de senos $M_b\succeq0$ y la covarianza $C_b-M_b\succeq0$ con $(C_b)_{jk}=\tfrac12(a_{|j-k|}-a_{j+k})$.
6. **Ramificación** solo en $b_1,\dots,b_7$. En cada caja se agregan secantes y cortes de McCormick, que acotan la brecha $z_k-b_k^2\le(h-\ell)^2/4$.

La raíz sin ramificar da 1.280007 con $(K,d)=(24,64)$. La brecha que queda se concentra en los senos de baja frecuencia ($z_2-b_2^2\approx0.12$, $z_3-b_3^2\approx0.06$), y por eso alcanza con ramificar en 7 coordenadas. Cada hoja se certifica por dualidad débil: con multiplicadores duales $y$, $\Omega\ge d_0-\|r\|_\infty\|x\|_1$, con una cota a priori de $\|x\|_1$ y aritmética de intervalos. 943 hojas dan cota y 135 son infactibles (rayos de Farkas).

### 3.3 1.38 y 1.40 (Akhtyamov, 9 y 12/12)

Toma esa formulación y la refuerza en tres frentes. Los detalles salen de sus README.

- **Más modos y más estructura:** $K=28$ en 1.38 y $K=44$ en 1.40. Multiplicadores tipo Putinar/Schmüdgen con pesos $(1,b_r,b_r^2)$ y polinomiales, Toeplitz ponderadas en 1D, matriciales y 2D, matrices de momentos acopladas ($M_{ab}$, $C_{ab}-M_{ab}$, $M_{\text{master}}$), conos SOCP 3D y Parseval ponderada.
- **OBBT (ajuste de cajas por optimización):** antes de ramificar, resuelve problemas auxiliares que acotan cada coordenada $a_1..a_6,b_1..b_6$ bajo $\Omega\le7/5$. Certifica 23 de esas cotas globales. La caja de partida queda mucho más chica, y eso explica por qué 1.40 necesita menos hojas (118) que 1.38 (154) y que Asm2026 (1078).
- **Verificador en Lean:** convierte todo el certificado en aritmética entera pura (factores Fejér–Riesz empaquetados en enteros, correlaciones por sustitución de Kronecker con base $2^{96}$, un trie de acumulación) y prueba la corrección de ese verificador. Así el certificado numérico queda dentro del kernel de Lean sin `sorry`. 1.40 ocupa 550 fragmentos y 69 MB de fuente; 31 hojas se cierran con una cota $L^1$ y 87 con aritmética de intervalos 6D.

**Lectura:** el avance de Akhtyamov de 1.38 a 1.40 es sobre todo de ingeniería de la relajación (más modos, OBBT, cortes acoplados). El avance conceptual grande es el paso de núcleos a momentos de Fourier con ramificación, que ya está en Asm2026. Su aporte propio más difícil de igualar es meter un certificado de decenas de MB en Lean.

## 4. Por qué la línea propia se estanca en 1.20

Comparación de $h_d^+$ (v0.9.0–v0.10.0) con la relajación de Fourier. Los puntos 1, 2 y 4 son inferencias razonadas; el 3 tiene evidencia numérica propia (sección 5).

1. **Base mal condicionada.** $h_d^+$ usa momentos de potencias $\mathbb E[X^k]$ y matrices de Hankel. Esas matrices son exponencialmente mal condicionadas con el grado, y en la práctica el grado útil quedó en 8 (el ensayo de grado 10 no cerró). La Toeplitz de Fourier con $K=44$ está bien condicionada.
2. **Cuánto ve la relajación del techo de densidad.** En $h_d^+$ el techo entra como positividad truncada de $c\rho-\mathcal L(Y)$ hasta grado $d$. El propio puente de v0.9.0 da una tasa $O((\log d/d)^{1/4})$, muy lenta. En Fourier, $\Omega I-T_g\succeq0$ con $K$ modos fuerza el techo a resolución aproximada $1/K$, y además se suma Parseval.
3. **Dónde está la no convexidad.** En $h_d^+$, $u$ depende cuadráticamente de todos los momentos, y se ramifica en una caja de dimensión comparable a $d$ con McCormick en todos los productos. En Fourier, la brecha de rango uno importante está en 6 o 7 senos de baja frecuencia: los modos altos se tratan de forma convexa y se ramifica solo en esas pocas coordenadas.
4. **Wall, beta y productos q** atacan la forma del extremizante (más útil para la cota superior o para entender la estructura). No suman restricciones a la relajación inferior.

Resumen: el estancamiento no es de cómputo ni de grado. Es de **base y formulación**. Subir el grado de Wall o de $h_d^+$ no va a llegar a 1.40.

## 5. Evidencia propia: reimplementación chica de la relajación de Fourier

Código propio del paquete local v0.11.0 (carpeta `c_prototipado/`, no incluida en esta rama) (Python, CVXPY 1.9.4 + Clarabel), escrito desde el manuscrito de Asm2026 sin usar su código. **Todo es numérico en punto flotante, no certificado.** El solver reporta a veces `optimal_inaccurate`.

| Ensayo | Resultado numérico |
|---|---:|
| Raíz, $K=8$, $d=32$, $L_b=4$ | 1.2289 |
| Raíz, $K=16$, $d=48$, $L_b=7$ | 1.2659 |
| Raíz, $K=24$, $d=64$, $L_b=7$ | **1.2800072** (Asm2026 reporta 1.280007) |
| Grilla uniforme 4 tramos en $b_1..b_4$, $K=16$ (256 hojas) | 1.2797 |
| B&B adaptativo, $K=16$, 80 iteraciones (unas 160 resoluciones) | 1.2805, subiendo |

Controles de solidez: con momentos exactos de $h=2\cdot\mathbf 1_{[-1/4,1/4]}$ ($\Omega=2$) y de la densidad escalonada $4/3,8/3$ ($\Omega=16/9$) el problema es factible con $\Omega$ menor o igual al real, como debe ser.

Qué muestra: (a) la formulación de Fourier en la raíz ya supera $h_8^+$, que necesitó 390 hojas; (b) la coincidencia a siete cifras con el manuscrito sugiere que la reimplementación es fiel; (c) la grilla uniforme gruesa casi no ayuda, porque la dificultad se concentra en una sola caja cerca de $b_1\in[0,1/4]$, $b_2\in[0,1/2]$, mientras que la ramificación adaptativa sí sube. Llegar a 1.36 requiere la profundidad que usó Asm2026 (hasta 30 niveles, $K=20$, 1078 hojas).

## 6. Qué puede aportar esta línea (evaluación)

| Opción | Valor para la frontera | Encaje con lo que ya tenés | Costo y riesgo |
|---|---|---|---|
| A. **Replay independiente de Akh2026d (1.40*)** | Alto: el asterisco cae con una verificación independiente | Alto: tu repo ya pasó Comparator, Lean y NanoDa en el mismo ecosistema de Palomar | Compilar 69 MB de Lean; correr código ajeno (pide tu ok) |
| B. **Puente al continuo del superior de Du (1.502664613334430*)** | Alto: es justo lo que le falta | Muy alto: tu repo ya tiene el puente formal escalonado → `Constant1a.C1a` para 262144 celdas | Generalizar a 8 388 608 celdas; memoria y tiempo de Lean |
| C. Verificador racional propio del certificado de Asm2026 | Medio: ya tiene replay Arb y MPFR | Alto: es tu patrón `verify.py` (dual + cota de caja) | Bajo |
| D. SDP de Fourier propio con certificados racionales, rumbo a >1.40 | Alto si sale; muy incierto | Medio | Alto: semanas de cómputo, competencia muy activa |
| E. Seguir con Wall, beta, q y más grado de $h_d^+$ | Bajo para la cota inferior | — | No recomendado |

Recomendación: **A y B primero** (aportan verificación, donde tu repo tiene ventaja), **C** como puente técnico hacia **D**, y **E** congelado con sus resultados negativos documentados.

## 7. Límites de este informe

- No se compilaron ni ejecutaron los repositorios de Akhtyamov ni de Asmeroth; lo que se dice de ellos sale de sus README y del manuscrito.
- Los valores de la sección 5 son de punto flotante y no constituyen cotas.
- El catálogo puede cambiar a diario: hay que volver a consultarlo antes de anunciar algo.

## Referencias

- Catálogo de Tao, constante 1a: https://teorth.github.io/optimizationproblems/constants/1a.html (copia del 12/12/2026).
- Akh2026a (1.30): https://github.com/akhtyamovpavel/c1a-lower-bound-lean4/tree/39f343fe3e2ed2ee97038697133164402a97afdd
- Akh2026b (1.31): https://github.com/akhtyamovpavel/c1a-lower-bound-lean4/tree/bcfd228e54ad67c5ab209a35ae24dfb439bf69b5
- Akh2026c (1.38): https://github.com/akhtyamovpavel/c1a-lower-bound-lean4/tree/634eb97b47b928dc5b53279a09c0178ef1030b80
- Akh2026d (1.40*): https://github.com/akhtyamovpavel/c1a-lower-bound-lean4/tree/6e5f9b8995acdfb20fb68a1e000b37949d2c435d
- Asm2026 (1.36029): https://github.com/Asmeroth/c1a-lower-bound-sdp-bnb/tree/850be92e85d25ce19d86729ef807bb58f1fcafc1
- Du2026-1a (superior): https://github.com/math-optimization-problems/c1a-sidon-autocorrelation/tree/6e48666980fb0fd65c8fb5dd04ba21a119f833e5
- Matolcsi y Vinuesa (2009): https://arxiv.org/abs/0907.1379
