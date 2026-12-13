# C1a v0.11.0 — Requisitos y plan

- **Fecha:** 2026-12-13 · **Base:** informe [2026-12-13_C1a_metodo_Akhtyamov_y_frontera_inferior.md](2026-12-13_C1a_metodo_Akhtyamov_y_frontera_inferior.md)
- **Decisión de partida:** la frontera inferior es 1.40* (Akh2026d, 12/12) con formulación de momentos de Fourier. La línea propia de momentos de potencias quedó en 1.20 por base y formulación, no por grado.

## 1. Objetivo

Pasar de momentos de potencias a momentos de Fourier, y aportar a la frontera desde la **verificación independiente**, donde el repo `c1a-certified-bounds` ya tiene infraestructura probada (Comparator, Lean, NanoDa, puente a `Constant1a.C1a`).

## 2. Fuera de alcance en esta versión

- Subir el grado de Wall o de $h_d^+$, los perfiles beta y los productos q. Quedan congelados con sus resultados documentados.
- Anunciar una cota nueva sin verificación independiente.
- Subir nada a `main`, abrir PR o issues, o escribir a autores sin decisión explícita del responsable.

## 3. Hitos y criterios de aceptación

| Hito | Entregable | Criterio de aceptación | Requiere ok del responsable |
|---|---|---|---|
| H1. Replay de Akh2026d (1.40*) | Informe de replay en clon limpio del commit `6e5f9b8`: `lake build`, chequeo de axiomas, Comparator/NanoDa | Compila sin `sorry`; solo `propext`, `Classical.choice`, `Quot.sound`; el enunciado coincide con `Constant1a.C1a`; tiempos y hashes registrados | Sí: implica correr código ajeno |
| H2. Puente al continuo de Du2026-1a | Generalización del puente escalonado del repo a N = 8 388 608 celdas, o análisis de qué falta | Teorema en Lean sobre `Constant1a.C1a` para el testigo de Du, o lista precisa de obstáculos | Sí, antes de publicar |
| H3. Verificador racional propio de Asm2026 | Script en `Fraction` que reconstruye filas y residuos desde `c1_cert_export.bin` y recalcula $d_0-\|r\|_\infty\|x\|_1$ | Reproduce ≥ 1.36028952297 en las 1078 hojas; detecta las 8 mutaciones de su suite | Sí: descarga de certificado ajeno |
| H4. Relajación de Fourier propia | Extensión del prototipo numérico del paquete local: B&B adaptativo, $K=20$, árbol exportable | Valor numérico ≥ 1.30 con árbol completo; luego certificado racional por hoja | No (código propio) |
| H5. Certificación en Lean de H4 | Solo si H4 supera la cota propia 1.3116928 con certificado racional | Comparator acepta | Sí |

Orden sugerido: H3 y H4 en paralelo (son propios y rápidos), H1 en cuanto lo autorices, H2 como línea larga.

## 4. Requisitos técnicos

- Python 3.11+, NumPy, SciPy, CVXPY y Clarabel para los prototipos numéricos. Verificadores sin flotantes (`fractions.Fraction`, enteros).
- Lean según `lean-toolchain` de cada repo auditado, en Linux con bubblewrap para Comparator.
- Toda cifra numérica se marca como no certificada hasta que un verificador exacto la confirme.
- Consultar el catálogo de Tao antes de cada presentación.

## 5. Riesgos

- La frontera se mueve a diario (1.36 → 1.38 → 1.40 en 11 días). Una cota propia nueva puede llegar tarde; el replay y el puente conservan valor aunque la cota cambie.
- Compilar Akh2026d puede pedir más memoria y tiempo que una máquina doméstica (69 MB de fuente).
