# Puente con la definición oficial de C1a

La definición fijada procede de `google-deepmind/formal-conjectures`, revisión
`9097e2f90e66d2f6244209cb1c07f7120d17ec53`, archivo
`FormalConjectures/OptimizationConstants/1a.lean`. Su cuerpo se conserva en
`C1aBounds/Defs.lean`; solo se sustituyen imports y se omiten atributos de registro.
La licencia de esa definición es Apache-2.0 y se conserva en `LICENSES/Apache-2.0.txt`.

`verificacion/verificar_definicion_oficial.py --fetch` contrasta el hash de la fuente
original y compara su expresión, salvo espacios, con Defs y Challenge.
Esta comprobación textual complementa la revisión matemática y no reemplaza Comparator.

## Cambio de escala

Para una densidad f de masa uno soportada en [0,1], se define
h(x) = 2 f(2x + 1/2). Los teoremas `integral_centered`, `centered_support` y
`convCont_centered` demuestran conservación de masa, soporte [-1/4,1/4] e identidad
(h*h)(t) = 2 (f*f)(2t+1). No se identifican máximos con supremos esenciales sin prueba.

## Cota inferior

Para cada f globalmente no negativa y perteneciente a L², se restringe f al
intervalo central: g = 1_[-1/4,1/4] f. La restricción es integrable y cuadrado-integrable.
Se escribe m = integral g y K = supremo oficial de la autoconvolución de f.

La integrabilidad de los productos L² y la desigualdad
2 f(t-x) f(x) ≤ f(t-x)² + f(x)² prueban que K es finito. Además K ≥ 0.
Si m = 0, la desigualdad requerida es inmediata.
Si m > 0, la función u(x) = g((x-1/2)/2)/(2m) es una densidad admisible en [0,1].
La positividad y g ≤ f implican (g*g)(t) ≤ K en el intervalo central duplicado;
fuera de él la convolución de g es cero. Por el cambio afín,
(u*u)(t) ≤ K/(2m²) para todo t, lo que también da la cota casi en todas partes.

El certificado inferior del laboratorio aplicado a u da
102476/78125 ≤ K/m², y por tanto (102476/78125)m² ≤ K.
`official_lower_inequality` demuestra esta afirmación con los cuantificadores oficiales.
Para pasar al supremo de constantes admisibles se demuestra por separado que ese
conjunto es acotado, usando una densidad escalonada sencilla de un único tramo.
La cota inferior final no depende del certificado superior de frontera.

## Cota superior

`memLp_stepFn` prueba que cualquier función escalonada finita de P09 está en L².
`exists_admissible_memLp_of_packed` refuerza el puente de Kronecker conservando sus
comprobaciones y agregando esa pertenencia. `certified_upper_bound_memLp` instancia
el mismo certificado superior, sin cambiar el binario ni las cuatro pruebas reflexivas.

El testigo centrado tiene masa uno, es no negativo y pertenece a L².
Su convolución está acotada puntualmente por dos veces la cota de la escala C.
Cada constante admisible oficial queda así acotada por la fracción declarada.
La constante cero es admisible, por lo que el conjunto del supremo es no vacío.
`official_upper_of_witness` y `C1aBounds.upper_bound` completan el argumento.

## Enunciados y validación

Los resultados públicos de `Solution.lean` son ahora:

- `C1aBounds.lower_bound`: 102476/78125 ≤ Constant1a.C1a.
- `C1aBounds.upper_bound`: Constant1a.C1a ≤
  6110077422976451092894456531124224/4066161782433173400478183764081361.

Los enunciados originales se conservan como `normalized_lower_bound` y
`normalized_upper_bound`. La compilación completa y la comprobación sin advertencias
pasaron. Ambos teoremas finales usan exclusivamente `propext`, `Classical.choice`
y `Quot.sound`; las salidas están en `logs/build_puente.log`,
`logs/solution_puente.log` y `logs/axiomas.json`.

Challenge solo importa Mathlib y contiene dos admisiones deliberadas de los enunciados.
Solution no importa Challenge y sus pruebas no dependen de dichas admisiones.
`comparator.json` nombra los dos teoremas; no hay huecos de definición.
Comparator aceptó ambas cotas con Lean y NanoDa en Linux para la revisión
`4154908`, desde un clon sin caché local. Véase la [evidencia](validacion_linux.md).
El diagnóstico adicional con-ron no obtuvo un veredicto antes del cierre del
entorno. La revisión humana y el registro Palomar siguen pendientes.
