# Contraste con el manuscrito actual

Referencia: *Finite-Time Breakdown for the Multidimensional Euler–Alignment System with Weakly Singular Kernels*, último texto adjuntado por el usuario. SHA256: `7eb7cc77eba494f1ebf3935f726c8aaac09d18e46e1bd5f372de04c7a65045d1`.
La referencia anterior de Downloads no debe usarse para definir el alcance.
Auditoría de enunciados, interfaces y dependencias del código desde `0ae6ad1`, actualizada tras cerrar el auxiliar de A y el jacobiano de C;
no certifica por sí sola todas las demostraciones informales del manuscrito.

## Dominio, ecuaciones y espacios

- Artículo: R^n, n>=2, 0<sigma<n. Lean: OriginSpace d es espacio euclídeo
  de dimensión d+1; para el artículo tomar d>=1. Las hipótesis hσ y hdim de
  ClassicalBlowup son exactamente 0<sigma<d+1. No aparece sigma<2.
- Ecuaciones: ClassicalInterval.Solution contiene la ecuación puntual de
  continuidad y todas las componentes de la ecuación de velocidad, con la
  integral real de alineación. Las derivadas espaciales de Fields son
  HasFDerivAt genuinas, no operadores postulados sin identificación.
- Artículo: rho en C_t(H^m inter W11), u en C_t(Linf inter dotH^{m+1}),
  entero m>n/2+1. Fields emplea C_t C_b^1 para rho y C_t C_b^2 para u,
  con rho continua en L1; ClassicalDensityW11.Regular añade integrabilidad
  y continuidad L1 de su derivada. No exige u en L2: compatible con el
  espacio homogéneo y con colas lentas. PERO falta un teorema Lean que
  derive esta interfaz clásica desde esos espacios de Sobolev, eligiendo
  representantes y probando continuidad temporal en las normas uniformes.
- Las ecuaciones temporales se exigen en el interior del intervalo compacto;
  los valores extremos se manejan por continuidad. No confundir esta
  representación con construcción de solución ni con su maximalidad.

## Correspondencia por resultados

| Enunciado del artículo | Código y estado |
|---|---|
| lem:frequency-decomposition | Descomposición y estimaciones de Fourier/Sobolev no formalizadas en EASLean. D. |
| lem:transport-estimates | No están las estimaciones Sobolev/commutadores completas del artículo. Las estimaciones clásicas de transporte existentes no las sustituyen. D. |
| lem:alignment-full | Integrabilidad y cota Linf: AlignmentIntegrability, AlignmentContinuity.abs_bound. Cota dotH^{m+1} pendiente. |
| lem:alignment-derivatives | Cotas de primeras derivadas coordenadas: AlignmentGradientBound. La formulación en espacios débiles W1inf y la cota global completa de segundas derivadas del artículo no están ensambladas. |
| lem:alignment-pointwise | Fórmula e integrabilidad de las derivadas coordenadas: AlignmentIntegrability, AlignmentDerivativeLimit, AlignmentGradient. Continuidad del gradiente: AlignmentGradientContinuity. Auxiliar de derivada completa C_b^1 VERIFICADO: AlignmentCbOne y AlignmentVectorCbOne (incluye fórmula coordenada y cotas de operador). Falta puente de Sobolev. |
| lem:mass-maximum | Conservación de masa desde EDP: ClassicalMass.conserved. No se ha encontrado un principio máximo global de velocidad derivado de Solution. |
| lem:density-Sobolev | Estimación H^m no formalizada. D. |
| lem:velocity-Sobolev | Estimación homogénea dotH^{m+1} no formalizada. D. |
| lem:density-gradient-L1 | Regular da la propiedad W11 como hipótesis; no demuestra la estimación evolutiva W11 del artículo. D. |
| cor:common-apriori-bound | La cota común Sobolev completa aún no está deducida de la EDP. D. |
| Construcción local y unicidad | Construcción por regularización y límite pendiente. Unicidad en la interfaz clásica: ClassicalUniqueness.equal/unique, con Regular. |
| Transporte, fórmula de flujo | ClassicalTransportFlow.exists_flow, ClassicalDensityCharacteristics y ClassicalStrictPositivity: flujo real bi-Lipschitz y transporte exponencial. ClassicalJacobian.exists_flow construye el flujo y su derivada genuina, prueba determinante positivo igual a exp(integral div u), y rho(t,X)*det(DX)=rho0. No hay matriz variacional ni sobreyectividad como hipótesis adicional. La continuidad de DX respecto al punto inicial y una interfaz explícita de difeomorfismo C1 no se afirman aquí. |
| thm:local-full-range | No formalizado como teorema de existencia Sobolev. Continuation contiene Grönwall abstracto con estimaciones como hipótesis; no equivale al criterio PDE de continuación. D. |
| lem:symmetry-flow | ClassicalInitialSign.parity, ClassicalOriginConditions.from_initial, ClassicalHalfSpaceHomeomorph y ClassicalSymmetryDerivatives.off_diagonal_zero: simetrías, invariancia/sobreyectividad, u(0)=0 y derivadas cruzadas nulas. Puente Sobolev pendiente. |
| lem:outward-sign | ClassicalInitialSign.outward_sign deriva signo desde datos iniciales mediante unicidad, reflexión, Duhamel, ínfimo y Grönwall. No supone que el ínfimo se alcance. B cerrado en clase clásica. |
| lem:origin-identities | ClassicalOriginDensity, ClassicalOriginVelocity, ClassicalBlockA y OriginCancellation derivan identidades en el origen y cancelación. Derivadas temporales interiores y continuidad hasta extremos; no se presupone intercambio de derivadas mixtas. A. |
| thm:pointwise | ClassicalBlowup.compression/time_bound/lifespan_le dan la compresión y cota recíproca de vida bajo existencia clásica compacta. No construyen la solución maximal Sobolev, ni prueban aún sus conclusiones adicionales de divergencia de integral del gradiente y principio máximo de velocidad. |
| Ejemplos suaves finales | La construcción y evaluación explícita de los datos gaussianos del artículo no están formalizadas como resultados en EASLean. |

## Hipótesis iniciales y alcance de E

La no negatividad inicial, paridad de rho y covariancia vectorial de u por
cada reflexión coinciden con la paridad por componentes del artículo.
El índice longitudinal es 0 en Lean (1 en el artículo); j.succ enumera las
componentes transversales. La condición x_j*u_j>=0 se exige inicialmente
para todos los puntos y componentes transversales. La compresión negativa
es la derivada longitudinal más la convolución singular en el origen.
No se supone signo longitudinal, momento de primer orden, densidad acotada
inferiormente por constante positiva, ni simetría rotacional.

lifespan_le usa un extremo WithTop R y soluciones en cada intervalo compacto
anterior, con la misma compresión inicial. No afirma que haya construido
una familia compatible ni un tiempo maximal de existencia Sobolev. Su
conclusión a priori es suficiente para acotar un extremo que D proporcione.

Por tanto, E no debe describirse como «todo thm:pointwise formalizado»:
lo verificado es su núcleo a priori de cota de vida en clase clásica.
A/B/C ya probados siguen siendo útiles; la versión nueva añade resultados
Sobolev y conclusiones cuya formalización queda pendiente.

## Orden y verificación

1. COMPLETADO: auxiliar clásico C_b^1 de A sin pedir continuidad extra a rho.
2. COMPLETADO: C, derivada en dato inicial, ecuación variacional, determinante DX y
   rho(t,X)*det(DX)=rho0. Ver ClassicalJacobian.exists_flow.
   El resultado no presupone existencia de la derivada ni de la matriz variacional.
3. Mantener el núcleo B/E verificado y registrar los enlaces de Sobolev.
4. D al final, incluyendo los resultados Sobolev y continuación anteriores.

El experimento PDEAtlas/Lean 4.36.0 sigue separado de EASLean/Lean 4.35.0.
IFCA 2590273 (aproximación L1) está completado según confirmación del usuario;
no se han leído nuevos registros remotos durante esta auditoría.
Compilar cada módulo nuevo, auditar #print axioms y después lake build EAS.

## Comprobación tras el cierre de A y del jacobiano de C

`lake build EAS`: Build completed successfully (9215 jobs), Lean 4.35.0.
Se han incorporado 14 módulos Lean en este tramo, todos importados en EAS.lean.
La auditoría específica de axiomas incluye todos los lemas nuevos y los
resultados principales anteriores de unicidad, reflexión, signo y vida.
Se conserva la distinción entre solución clásica dada y existencia Sobolev.
No se ha cambiado el entorno PDEAtlas ni se han lanzado trabajos remotos.
