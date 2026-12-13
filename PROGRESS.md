# Estado de EASLean

Última comprobación: 13 de diciembre de 2026. Lean y Mathlib **4.35.0**.
La revisión de partida es `7296993`. `lake-manifest.json` fija las revisiones
exactas de Mathlib y sus dependencias.

## Compilación y axiomas

La compilación conjunta local terminó con:

```text
Build completed successfully (9170 jobs).
```

Los resultados principales auditados con `#print axioms` usan solamente
`propext`, `Classical.choice` y `Quot.sound`. Los módulos añadidos no contienen
`sorry`, `admit` ni nuevas declaraciones axiomáticas. La propiedad `Unique`
se recibe como hipótesis explícita donde corresponde: todavía no está probada.

Para preparar otra copia:

```sh
elan toolchain install leanprover/lean4:v4.35.0
lake exe cache get
lake build EAS
```

## A · Origen y Riccati

Ensamblaje analítico verificado desde los campos y las EDP clásicas:
integrabilidad, cortes, continuidad débil, identidades de origen, cancelación
longitudinal y comparación de Riccati. `ClassicalInterval.compression` obtiene
la cota temporal y la compresión puntual. `ClassicalInterval.lifespan_le`
permite un tiempo máximo inicialmente infinito.

Las propiedades propagadas necesarias de B–C ya se conectan mediante
`ClassicalSymmetricBlowup`. Falta empaquetar como resultado auxiliar global
la pertenencia del operador de alineación a `C_b^1`; las derivadas y cotas
concretas usadas en A sí están verificadas.

## B · Reflexiones y signo transversal

`ClassicalSignFromParity.outward_sign` conecta la EDP real con el signo usando
el flujo construido, el ínfimo espacial, Duhamel, pesos y Grönwall. No supone
que el ínfimo se alcance. La densidad no negativa durante la evolución se
deduce de la densidad inicial.

`AlignmentReflection`, `ReflectionCalculus`, `ClassicalReflectionFields` y
`ClassicalReflection.solution` prueban la covariancia real por reflexión,
incluidos los campos, las derivadas espaciales y ambas ecuaciones.
`ClassicalDensityW11.Regular` añade la regularidad de densidad `C_t W^{1,1}`
del manuscrito y prueba que la reflexión la conserva.

**Pendiente principal:** demostrar la unicidad de la EDP en esa clase.
`ClassicalParity.from_uniqueness` propaga las simetrías iniciales bajo esa
hipótesis explícita; no es una prueba completa de unicidad.

Ya hay piezas verificadas para demostrarla: diferencia de las fórmulas de
gradiente singular (`AlignmentGradientStability`), ecuaciones de diferencias
de densidad y velocidad sobre características, identidad integral de densidad,
cota de la fuente por la traza y una estimación general de transporte `L1`.
Falta aplicarlas a los campos clásicos, cerrar las tres estimaciones de
`delta_rho` en `L1` y `Linf` y de `delta_u` en `W1inf`, y ensamblar Grönwall.

## C · Flujo y densidad

Flujo real construido desde cualquier tiempo, sobreyectividad global y del
semiespacio, transporte exponencial de densidad y positividad desde el dato
inicial. El flujo y su inversa son bi-Lipschitz. Hay homeomorfismos del
semiespacio cuando la velocidad normal se anula en su frontera.

`ClassicalTransportFlow.exists_flow` reúne en un mismo flujo identidad inicial,
continuidad conjunta, ODE real y cotas Lipschitz uniformes en ambas direcciones.
`BiLipschitzVolume`, `BiLipschitzIntegral` y `FlowL1Transport` proporcionan cotas
de volumen y transporte `L1` sin suponer un jacobiano.

**Pendiente:** dependencia diferenciable respecto de la partícula inicial,
jacobiano exacto y cambio de variables/transporte de masa exacto. No se afirma
que el flujo construido sea ya un difeomorfismo `C1`.

## D · Existencia local y continuación

Grönwall y continuación abstractos disponibles; construcción de soluciones
EDP abierta y reservada para el final. El experimento PDEAtlas con Lean 4.36.0
permanece separado de este repositorio.

Según la confirmación del IFCA, el trabajo **2590273 está completado**:
`DensityL1.lean` sobre PDEAtlas `69b65dd04186182aa355898ce14a82f2ba3a8834`.
Construir características de una solución dada no construye soluciones EDP.

## E · Teorema principal

`ClassicalSymmetricBlowup.time_bound` y `lifespan_le` ensamblan A–B–C desde
simetrías propagadas y condiciones iniciales de positividad, signo y compresión.
`ClassicalInitialBlowup.time_bound` parte de simetrías iniciales y regularidad
`W11`, pero conserva la unicidad como hipótesis explícita pendiente.

**El teorema completo del artículo aún no está cerrado.** Falta demostrar
unicidad, eliminar esa hipótesis y terminar el empaquetado del enunciado final.
La construcción de existencia local de D es independiente del resultado a priori.

## Orden para continuar

1. Aplicar `FlowL1Transport` a `ClassicalDensityDifferenceIntegral`, usando
   `ClassicalTransportFlow` y la regularidad `W11`.
2. Cerrar las estimaciones `Linf` de densidad y `W1inf` de velocidad.
3. Concluir unicidad por Grönwall y cerrar la propagación de paridad de B.
4. Completar E y contrastarlo con las hipótesis del manuscrito.
5. Completar jacobiano y transporte exacto de C; dejar D para el final.

## Notas técnicas

No ejecutar dos procesos Lake simultáneos en la misma copia.
`BoundedClassicalHessian` fija la métrica del operador anidado a su norma.
Las instancias locales de Hessiano en `ClassicalReflectionFields` resuelven
los diamantes de topología, estructura aditiva y módulo; no hacerlas globales.
