# P12 — Validación de las mejoras de frontera

La verificación usa la escala `S = 2C`, con `C` para densidades no negativas
de masa uno sobre `[0,1]`. En el registro consultado el 30 de noviembre de
2026, las referencias inferiores y superiores más fuertes anunciadas figuran
con revisión independiente pendiente. La comparación describe esa consulta.
[Registro de C1a](https://teorth.github.io/optimizationproblems/constants/1a.html).

| Extremo | Fracción certificada en Lean (escala S) | Fracción de referencia en S |
|---|---:|---:|
| Inferior | 102476/78125 (`1.3116928`) | 13115/10000 (`1.3115`) |
| Superior | 6110077422976451092894456531124224/4066161782433173400478183764081361 (`1.502664613438034`) | 24440309691768679463247675392/16264647129627086646956500225 |

El [registro de avance](avance_laboratorio.md) describe la búsqueda inicial de los
certificados, los controles y las fuentes fijadas; la etapa `v2` amplía la cota
inferior con un certificado original en malla `P = 4096` verificado de extremo a
extremo en el kernel de Lean 4 (`P12.CotaInferiorFrontera`).
La [auditoría conjunta](../logs/auditoria_laboratorio.json) registra 53 módulos, 345 declaraciones
(20 módulos y 114 declaraciones en P12), seis figuras y los controles negativos
del repositorio.

## Instancia superior

El vector se obtiene como `bᵢ = 100 aᵢ + δᵢ`, con `a` el testigo publicado
y `δ` el delta comprimido del repositorio. El verificador entero confirma
masa 63766462834574519, máximo 11654047819092657266415513098 y un solo
desplazamiento máximo, el 329942 desde cero. La fracción en C es
`N * max(b*b) / (∑ bᵢ)²`.

`P12.Kronecker` demuestra que el cuadrado del entero empaquetado codifica
la convolución sin acarreos cuando `N * amax² < B`. Las cotas por dígito y la
suma de los dígitos se conectan con `P09.InterfazP10.intAutoconv` y con el
puente continuo de P10. El código de Kronecker adapta la formalización MIT
de Kirschenman. [Revisión fijada](https://github.com/willk30/optimization-certificates/tree/c1ead4cfdde623a57d3a60f8b8abe56337095927/c1a-upper).

La instancia usa `B = 2^112`, con 14 bytes little endian por celda.
Se genera un binario local de 3670016 bytes, SHA-256
`a685a46a9241cbc539d073b46e03ff7273f93e9301de06d74055275b5904c3be`.
El experimento Lean lee el archivo y construye un literal de tipo `Nat`.
El kernel comprueba las propiedades del literal. El origen de los bytes se
contrasta con el hash de la referencia y con la reconstrucción exacta del delta.
El experimento de 262 144 celdas es una comprobación separada de la
auditoría de 287 declaraciones de la biblioteca. La compilación estricta
produjo el archivo `.olean` con código 0. La salida de axiomas fue
`[propext, Classical.choice, Quot.sound]` para
`P12.SuperiorEmpaquetada.certified_upper_bound`.
La repetición sobre el código auditado del commit `589589b` también terminó
con código 0 y la misma lista de axiomas.

### Cómo se obtuvo el perfil

Con masas normalizadas `p`, para cada borde de los ocho huecos interiores
más largos se creó una dirección de masa cero. Reparte una unidad entre las
64 celdas contiguas del hueco y la retira de las 128 celdas positivas
vecinas en proporción a su masa. Se añadieron 16 direcciones que ponderan
los bloques del soporte y compensan la masa en todo el perfil.

Para cada paso `ε` del registro de avance, el programa minimizó un techo
`z` de `2N(p*p)[k] + ε·4N(p*d)[k]` sobre los desplazamientos incluidos.
Los coeficientes de las direcciones hacia huecos están en `[0,1]` y los
de las direcciones de bloques en `[-1,1]`. Los desplazamientos faltantes
se eligieron examinando el techo linealizado en toda la malla. El valor
real de cada propuesta se volvió a evaluar por FFT. Una vez seleccionada,
se escaló su altura máxima a 10¹⁴, se redondeó a enteros y se recalculó la
cota usando la masa entera resultante. El argumento de Lean verifica
el certificado final y cubre todos los desplazamientos de la densidad.

Desde la raíz, usar un archivo de salida nuevo y una ruta absoluta.

```powershell
$exp = 'c_prototipado/experimentos/P12'
$env:P12_PACKED_WITNESS = Join-Path ([IO.Path]::GetTempPath()) 'p12_alturas_112.bin'
$prueba = Join-Path ([IO.Path]::GetTempPath()) 'p12_superior.olean'
python -B -W error "$exp/empaquetar_frontera_lean.py" RUTA_AL_JSON "$exp/datos/frontera_superior_delta.json.gz" $env:P12_PACKED_WITNESS
Set-Location c_prototipado/mathlibLab
lake build
lake env lean -DwarningAsError=true -o $prueba Experimentos/P12/SuperiorEmpaquetada.lean
```

## Instancia inferior certificada de extremo a extremo en Lean 4 (`P = 4096`)

Se construyó de forma independiente un nuevo certificado en la malla uniforme
`x_j = j / 16384` (`P = 4096`, `4097` nudos en `[0, 1/4]`) con `59` núcleos
triangulares de anchuras 5-suaves (divisores de `4096 · 9 · 5 = 184320`),
`α = 16`, dos testigos racionales con denominador `10^10` y denominador común
compacto `kd = 2073600000000000` (51 bits). El archivo JSON
[`frontera_inferior_13116928.json`](../certificados/inferior.json)
ocupa `72951` bytes (SHA-256
`0c98139cebda01d9ece0cd254e0adf8c70685da0db0118029d04753fc748a69a`).

La demostración completa en Lean 4 está integrada en la biblioteca aprobada
(`MathlibLab.lean`), sin `sorry`, sin `native_decide` y únicamente con los
axiomas estándar `[propext, Classical.choice, Quot.sound]`:

- `P12.ParsevalAutoconv`: identidad de energía `‖g*g‖₂² = ‖g⋆g‖₂²` por Tonelli
  (`ENNReal`), varianza de emparejamiento de autocorrelación y puente desde la
  clase centrada en `[-1/4, 1/4]` hasta `P11.IsAdmissible` (reutilizando
  `P12.Truncacion` y `P12.BesselEnergia`).
- `P12.NucleoTiendas`: positividad de Gram por solapamiento de cajas (sin
  transformada de Fourier), interpolación afín de sombreros, secante de `cosh`
  y dominación de potenciales en `[-1/4, 1/4]`.
- `P12.IntegralesHiperbolicas`: integrales exactas por teorema fundamental del
  cálculo y encerramientos racionales de `cosh`/`sinh` con cola geométrica.
- `P12.KroneckerConvolucion`: multiplicación entera `O(P log P)` por empaquetado
  *bottom-up* y desempaquetado recortado estructural (`kronecker_conv_slice_eq`),
  más cota polinomial entera `coshPolyNum` evaluada por Horner.
- `P12.VerificadorInferior`: verificador reflexivo de pasada única (`scanV1Aux`,
  `scanV2Aux`, `checkScalar`) y teoremas maestros `lower_bound_of_cert` y
  `eLpNorm_lower_bound_of_cert`.
- `P12.CotaInferiorFrontera`: instancia el certificado `P = 4096` mediante
  `decide +kernel` (`~95 s` en este equipo) y demuestra:
  - `autoconv_lower_bound_13116928`: `(51238 : ℝ) / 78125 ≤ M` (`C ≥ 0.6558464`),
  - `autoconv_lower_bound_S_13116928`: `(102476 : ℝ) / 78125 ≤ 2 * M` (`S ≥ 1.3116928`),
  - `autoconv_eLpNorm_ge_13116928`: `ENNReal.ofReal (51238 / 78125) ≤ eLpNorm (convCont f f) ⊤ volume`.

Reproducción desde la raíz del repositorio:

```powershell
$exp = 'c_prototipado/experimentos/P12'
python -B -W error "$exp/generar_p4096_suave.py"
python -B -W error "$exp/emitir_lean_inferior_frontera.py"
Set-Location c_prototipado/mathlibLab
lake build
lake env lean -DwarningAsError=true MathlibLab.lean
```

### Antecedente histórico (`P = 512`, `3278369/2500000 = 1.3113476`)

Se conserva el certificado previo de 19 sombreros sobre 513 nudos
(`frontera_inferior_13113476.json`) y sus módulos `P12.MargenesFrontera`,
`P12.SchurEnergia`, `P12.BesselEnergia`, `P12.CierreEnergia` y `P12.Truncacion`
sin alterar sus fuentes integradas. Las envolventes de esa etapa fueron
`E ≥ 3200301256757/10^12`, `μ ≤ 858360155646/10^12` y
`V ≤ 3411373220057/10^12`, verificables con:

```powershell
$exp = 'c_prototipado/experimentos/P12'
python -B -W error "$exp/auditar_envolventes.py" "$exp/datos/frontera_inferior_13113476.json"
```

Una revisión matemática independiente externa de ambos certificados de frontera
sigue siendo un paso recomendado antes de considerar el resultado definitivo en
la literatura.
