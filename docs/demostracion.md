# Enunciados y método

Para una densidad no negativa f de masa uno soportada en [0,1], C es el
ínfimo de la norma esencial supremo de f*f. En soporte [-1/4,1/4], la
normalización es S=2C mediante h(t)=2f(2t+1/2).

La cota inferior prueba universalmente 51238/78125 ≤ M cuando M domina
casi en todas partes a f*f. Usa 59 núcleos triangulares, dos potenciales,
positividad de Gram por solapamiento de cajas, complemento de Schur,
la identidad de energía autoconvolución/autocorrelación, Cauchy–Schwarz,
interpolación afín entre nudos, encerramientos hiperbólicos y truncación L²/L¹.
El certificado finito se comprueba en el kernel mediante `decide +kernel`.

La cota superior construye una densidad escalonada de 262144 celdas.
Para alturas b, masa A y máximo de convolución entera M, su pico es NM/A².
La convolución es lineal entre nudos. El empaquetado de Kronecker con base
2^112 y la condición N·max(b)² < 2^112 permiten verificar todos los coeficientes
mediante un cuadrado entero, sin acarreo. La prueba conecta esos coeficientes
con la integral continua usada por `P11.IsAdmissible`.

`Solution.lean` demuestra ahora las dos cotas directamente sobre `Constant1a.C1a`.
Los enunciados locales se conservan como `normalized_lower_bound` y
`normalized_upper_bound`. El cambio de escala, los cuantificadores L² y las
condiciones de los supremos se prueban en los módulos del
[puente oficial](puente_oficial.md). Comparator aceptó ambas cotas con Lean y NanoDa en Linux; la
[evidencia](validacion_linux.md) distingue esa aceptación de la revisión humana
y del registro externo, todavía pendientes.
