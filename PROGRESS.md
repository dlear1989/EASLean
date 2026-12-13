# Estado de EASLean

Actualización: 13 de diciembre de 2026. **Lean y Mathlib 4.35.0**.
Base del teorema a priori: commit local `13cfce7`, sobre `152fdaa` y la referencia `7296993`.
La subida a GitHub sigue pendiente de autenticación; los fuentes están en el portátil.

## Referencia actual y alcance

El último manuscrito pegado por el usuario incluye teoría local Sobolev para
todo 0<sigma<n. El contraste detallado está en `MANUSCRIPT_AUDIT.md`.
Las afirmaciones de coincidencia anteriores se refieren al núcleo clásico
a priori; aún falta el puente desde la clase de Sobolev actual.
Ya se han incorporado el principio máximo inviscido de velocidad y los
ejemplos gaussianos con su umbral Gamma y su aplicación a priori.
Quedan las cotas Sobolev de construcción y el criterio PDE de continuación.
El porcentaje anterior de E correspondía a la cota a priori,
no a todas las conclusiones de thm:pointwise del manuscrito actual.

## Resultado principal verificado

`EAS.ClassicalBlowup.lifespan_le` demuestra la cota del tiempo de vida

$$T_* \le \frac{1}{-g_0},\qquad
 g_0=\partial_1 u_1(0,0)+\int_{\mathbb R^n}|y|^{-\sigma}\rho(y,0)\,dy<0.$$

Parte de las hipótesis iniciales y de la clase clásica del manuscrito, para
**todo el rango 0 < sigma < n**. No presupone unicidad, paridad propagada,
signo propagado, existencia de características ni sobreyectividad del flujo.
`ClassicalBlowup.compression` incluye la compresión puntual de Riccati.

Es el resultado a priori del artículo: presupone una solución clásica sobre
cada intervalo compacto anterior a T*. La construcción de soluciones locales
sigue siendo una tarea independiente de D.

## Comprobación reproducible

La compilación conjunta más reciente pasó con `Build completed successfully (9230 jobs)`,
incluidos el auxiliar escalar/vectorial C_b^1 y los enlaces variacionales de C (13 de diciembre).
Los resultados principales auditados con `#print axioms` usan solamente
`propext`, `Classical.choice` y `Quot.sound`; no se añaden axiomas de EDP.
`lake-manifest.json` fija las revisiones exactas de las dependencias.

```sh
elan toolchain install leanprover/lean4:v4.35.0
lake exe cache get
lake build EAS
```

## A · Origen y Riccati

El núcleo analítico está ensamblado desde los campos y las EDP reales:
integrabilidad, cortes, continuidad débil, identidades de origen, cancelación
longitudinal y comparación de Riccati. Las propiedades de B–C se deducen ahora
de los datos iniciales mediante `ClassicalOriginConditions.from_initial`.

El auxiliar global clásico C_b^1 está VERIFICADO, incluida la versión
vectorial: `AlignmentCbOne.exists_bounded_derivative` y
`AlignmentVectorCbOne.exists_bounded_derivative`. La función coincide con
la integral real de alineación (por componentes), y su derivada completa
es HasFDerivAt genuina, continua y uniformemente acotada.
`AlignmentFrechet.hasFDerivAt` pasa al límite en norma de operadores;
`AlignmentCbOne.contDiff` da explícitamente ContDiff R 1.
La densidad puede ser L1/Linf con signo, sin continuidad adicional.
El incremento de velocidad conserva el rango completo 0<=sigma<n.

Esto cierra el auxiliar clásico analítico pendiente de A. La traducción
desde los espacios de Sobolev del manuscrito sigue pendiente en D.

## B · Reflexiones y signo transversal

**Cerrado para la clase clásica del manuscrito.**

- `ClassicalUniqueness.equal` y `.unique` prueban la unicidad desde las EDP.
- `ClassicalInitialSign.parity` propaga las simetrías iniciales.
- `ClassicalInitialSign.outward_sign` preserva el signo transversal desde
  el dato inicial, sin asumir paridad o signo durante la evolución.
- La prueba de signo usa el ínfimo espacial, Duhamel, pesos y Grönwall;
  no requiere que el ínfimo se alcance.

La unicidad utiliza cuatro estimaciones derivadas de la EDP: diferencia de
densidades en L1 y Linf, diferencia de velocidades en norma uniforme y
diferencia de sus derivadas en norma uniforme. El último paso compara
incrementos entre características; no supone un intercambio de derivadas
espaciales y temporales. Las cotas del núcleo conservan el incremento de
velocidad en todo el rango singular permitido.

`ClassicalDensityW11.Regular` expresa la parte C_t W^{1,1} de la densidad que
el manuscrito necesita para la unicidad. Fields ya contiene C_t L1 y C_t C_b^1
para rho y C_t C_b^2 para u, con las derivadas espaciales genuinas.

## C · Flujo y densidad

Verificados:

- Construcción del flujo real desde cualquier tiempo, flujo hacia atrás,
  sobreyectividad global y del semiespacio, continuidad conjunta y
  homeomorfismos bi-Lipschitz con cotas uniformes de flujo e inversa.
- Transporte exponencial de densidad y conservación de no negatividad.
- `ClassicalStrictPositivity.density_pos`: positividad estricta puntual
  desde densidad inicialmente estrictamente positiva, sin cota inferior uniforme.
- `ClassicalMass.conserved`: conservación de masa desde la EDP real.
  Se obtiene con cortes compactos y errores de flujo que tienden a cero;
  no supone jacobiano, primer momento finito ni positividad de rho.
- `ClassicalSymmetryDerivatives.off_diagonal_zero`: derivadas cruzadas de
  velocidad nulas en el origen desde las simetrías iniciales.
- Distorsión de volumen y transporte L1 mediante flujo bi-Lipschitz.

El jacobiano solicitado está VERIFICADO: `ClassicalJacobian.exists_flow`
parte únicamente de `ClassicalInterval.Solution`, construye un flujo
biyectivo con la ODE real, y demuestra para todos los puntos y tiempos:

- Diferenciabilidad respecto a la partícula inicial.
- det(D_a X(t,a)) = exp(integral de div u(s,X(s,a))).
- det(D_a X)>0 y rho(t,X(t,a))*det(D_a X)=rho(0,a).

La derivada es fderiv genuina. `ClassicalDifferentiableFlow.exists_flow`
la identifica mediante `HasFDerivAt` con una solución construida de la
ecuación variacional; `ClassicalVariationalFlow.exists_variation` y
`FiniteLinearODE.exists_solution` construyen esa solución en todo el
intervalo compacto. `LinearPiODE` usa un recorte coordenado, Picard–Lindelöf
y Grönwall; `FlowFrechetCriterion` controla el resto cuadrático real.
`FlowDerivativeMatrix` representa DX en la base euclídea canónica.
`MatrixLiouville` prueba Jacobi sin suponer previamente invertibilidad.

Actualización: `ClassicalC1Flow.exists_flow` prueba continuidad espacial de
DX y proporciona para cada tiempo un homeomorfismo con aplicación e inversa
ContDiff R 1: la parte pendiente del difeomorfismo C1 queda cerrada. El enlace desde los espacios Sobolev del
manuscrito a la solución clásica de entrada sigue pendiente en D.

## D · Existencia local y continuación

Sin cambios: Grönwall y continuación abstractos disponibles; construcción
EDP abierta y reservada para el final. PDEAtlas/Lean 4.36.0 permanece separado.
El IFCA 2590273 está completado según confirmación previa del usuario:
DensityL1.lean sobre PDEAtlas `69b65dd04186182aa355898ce14a82f2ba3a8834`.

## E · Teorema principal

**Verificado el teorema a priori de tiempo de vida finito.**

Las entradas clásicas de `ClassicalBlowup` coinciden con las condiciones
de simetría y compresión del manuscrito (puente Sobolev aún pendiente):
solución en la clase clásica, rho inicial no negativa y par en cada coordenada,
velocidad inicial impar en su propia coordenada y par en las otras,
signo transversal inicial y compresión inicial negativa.
La paridad de velocidad se expresa como covariancia vectorial por reflexión;
la fórmula `reflectCoord_apply` da exactamente las paridades por componentes.
Lean usa n=d+1 e índice longitudinal 0; los transversales son j.succ.
El artículo con n>=2 se obtiene tomando d>=1.

Dentro de la interfaz clásica no queda una hipótesis adicional de unicidad,
flujo o estimaciones de fuente en este resultado. La existencia de esa
solución y su construcción desde los datos Sobolev corresponden a D. Las interfaces condicionales anteriores siguen
existiendo como lemas reutilizables; el punto de entrada final es
`ClassicalBlowup`, no `ClassicalInitialBlowup`.

## Orden para retomar

1. Auxiliar global clásico C_b^1 de A completado.
2. Diferenciabilidad del flujo y jacobiano exacto de C completados.
   Continuidad de DX e interfaz de difeomorfismo C1 también completadas.
   El puente Sobolev y la construcción local siguen en D, al final.
3. Mantener el teorema a priori E como referencia ya compilada.
4. Después abordar existencia local de D en su entorno separado.

No ejecutar dos procesos Lake simultáneos en la misma copia.
Respetar las instancias locales del Hessiano en ClassicalReflectionFields.
Para distancias uniformes de derivadas se usa `dist` de funciones acotadas;
esto evita diamantes de instancias y conserva la norma uniforme correcta.

## E · Principio máximo de velocidad (nuevo)

`ClassicalVelocityMaximum.antitoneOn` está verificado: para cualquier
solución clásica de Euler–alignment con densidad inicialmente no negativa,
0<=sigma<n, la norma uniforme real de velocidad es no creciente en [0,T].
`norm_le_from` compara cualesquiera dos tiempos, sin imponer simetrías,
W11 extra, máximo espacial alcanzado, flujo ni positividad propagada.
Los datos de flujo y positividad se deducen de Solution y del dato inicial.

La prueba usa proyecciones lineales y un ínfimo truncado en todo el espacio,
Duhamel y Grönwall. `VectorAlignment` identifica el ensamblaje vectorial
con la integral de Bochner y prueba que cada proyección satisface la misma
alineación escalar. Esto demuestra el principio máximo del sistema original;
la versión con viscosidad del lema mass-maximum del manuscrito queda en D.

Compilación completa: Build completed successfully (9220 jobs).
Los axiomas impresos son solamente los tres estándar.
El punto del principio máximo quedó guardado en el commit 4a715c2.
La incorporación posterior de los ejemplos se describe a continuación.

## E · Ejemplos gaussianos (nuevo)

Se construyen los datos del manuscrito para n=d+1, 0<sigma<n:
- rho0=pi^(-n/2)*exp(-norm(x)^2), positiva, suave, acotada y de masa uno.
- u0=(-lambda*x0,c1*x1,...)*exp(-norm(x)^2), suave y acotada.
- Todos los momentos polinomiales de rho0 y u0 son integrables.
- Paridades y signo transversal; derivada longitudinal genuina -lambda.
- Convolución singular exacta Gamma((n-sigma)/2)/Gamma(n/2).
- La velocidad genera todo el espacio si lambda,cj>0.
- Los coeficientes transversales distintos rompen covariancia bajo un
  cuarto de vuelta que se demuestra isométrico.

GaussianBlowup.time_bound y lifespan_le aplican la cota explícita
1/(lambda-Gamma((n-sigma)/2)/Gamma(n/2)) a soluciones clásicas dadas.
GaussianExamples.exists_data proporciona coeficientes positivos y distintos
con compresión inicial exactamente -1, sin asumir la existencia de datos.

No se ha construido una solución local para estos datos: D permanece
pendiente, junto al puente formal de pertenencia Sobolev/Schwartz y al
criterio de continuación que dará la divergencia de integral del gradiente.
No se ha modificado PDEAtlas ni se han lanzado trabajos IFCA en este tramo.

Verificación final del principio máximo y los ejemplos:
Build completed successfully (9226 jobs). Se auditan todos los lemas nuevos
junto con los resultados principales previos de A, C y E: 50 declaraciones.
El desarrollo sigue usando Lean/Mathlib 4.35.0 y no añade axiomas de EDP.

## C · Cierre de la regularidad C1 del flujo

ClassicalC1Flow.exists_flow: solución clásica -> flujo real con identidad
inicial y ODE, derivada espacial continua y, para cada tiempo, homeomorfismo
cuyas aplicación e inversa son ContDiff R 1. No supone esas propiedades.
VariationalContinuity compara dos soluciones variacionales por Grönwall;
VariationalInvertibility deduce inyectividad por estabilidad hacia atrás.
La dimensión finita y el teorema inverso proporcionan regularidad de la inversa.
Compilación completa correcta: 9229 tareas. Axiomas principales: los tres estándar.
D comienza por la construcción viscosa del manuscrito; no se ha construido
ni se ha cambiado de versión Lean. PDEAtlas sigue en entorno separado.

## D · Primer auxiliar de la construcción viscosa

HeatTimeFactor.integral: integral_0^t [eps*(t-s)]^(-1/2)=2*sqrt(t/eps).
HeatTimeFactor.exists_contraction_time: para eps>0 y constante finita C,
existe T>0 con C*(T+sqrt(T/eps))<1/2. Son auxiliares verificados de la
construcción del manuscrito; no prueban por sí solos existencia de la EDP.

La auditoría inicial de bibliotecas y el orden exacto de construcción están
en BLOCK_D_PLAN.md. PDEAtlas (4.36.0) permanece separado de EASLean (4.35.0).
Se ha revisado el teorema público Meyers–Serrin y la documentación de calor;
no se han integrado dependencias externas ni se han auditado aún sus
estimaciones en las cuatro normas simultáneas de nuestro punto fijo.
El siguiente paso es recuperar el lote IFCA D-molif-L1-2590273 completo,
leer DensityL1.lean y sus registros y reproducir su auditoría fijando revisión.
No se han lanzado compilaciones IFCA en este tramo.

Verificación final de C1 y primer auxiliar D: 9230 tareas correctas.
