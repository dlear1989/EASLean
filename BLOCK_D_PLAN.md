# Bloque D: construcción local y continuación

Referencia: último manuscrito del usuario, sección Local existence and continuation,
prueba de thm:local-full-range. Todo el rango 0<sigma<n; no reducir a sigma<2.

## Lo que ya está verificado

A, B y la cota a priori de E permanecen verificadas. C está completo también
como flujo de difeomorfismos C1 por tiempo: ClassicalC1Flow.exists_flow.
El principio máximo INVISCIDO y los ejemplos gaussianos de E están probados.
La existencia de datos gaussianos no constituye existencia de soluciones.

HeatTimeFactor.integral verifica exactamente el factor de la construcción:
integral_0^t [eps*(t-s)]^(-1/2) ds = 2*sqrt(t/eps), para eps>0, t>=0.
HeatTimeFactor.tendsto_zero y exists_contraction_time prueban que
C*(T+sqrt(T/eps)) se puede hacer menor que 1/2 con T>0, para eps fija.
No se han supuesto probadas las estimaciones del calor ni el mapa de la EDP.

El IFCA 2590273 está completado según confirmación expresa del usuario.
Su fuente original verificada sigue pendiente de recuperar en el portátil:
~/eas-lotes/D-molif-L1-2590273/DensityL1.lean, sobre PDEAtlas
69b65dd04186182aa355898ce14a82f2ba3a8834. No reescribir esa prueba antes de
leer el fuente y los registros originales. Aviso de estilo pendiente: theorem
frente a def. La compilación previa del IFCA no se ha repetido aquí.

## Ruta de construcción que sigue el manuscrito

1. Recuperar el lote IFCA y reproducir su auditoría de axiomas en el entorno
   PDEAtlas fijado; identificar los lemas exactos de un mismo molificador
   para rho y sus componentes derivadas. Añadir positividad y convergencia
   simultánea H^m, W11, Linf y dotH^{m+1} en la forma que exige el manuscrito.
2. Fijar una representación completa de los espacios del artículo:
   rho: H^m inter W11; u: Linf inter dotH^{m+1}, m entero>n/2+1.
   No sustituir velocidad homogénea por H^{m+1} inhomogéneo, que añadiría L2.
   Formalizar las inclusiones en la interfaz clásica ya usada en EASLean.
3. Estimaciones Sobolev de productos/commutadores y cota alta de alineación
   (lem:alignment-full); la cota clásica C_b^1 ya cerrada no sustituye esto.
4. Calor en todo R^n: contractividad en las normas necesarias, derivación de
   convoluciones, ganancia de una derivada con factor tau^(-1/2), Duhamel y
   continuidad fuerte inicial. No usar sin adaptación teoremas de dominios
   acotados, condiciones Dirichlet ni datos de soporte compacto.
5. Mapa integral viscoso, estimaciones de diferencias e invariancia de bola;
   punto fijo por eps>0. HeatTimeFactor cubre la elección numérica del tiempo.
6. Positividad y principio máximo VISCOSO; estimaciones uniformes Sobolev,
   W11 y Hessiano; extensión a un tiempo común independiente de eps.
7. Compactitud, control de colas, paso al límite en la alineación singular,
   continuidad fuerte temporal y conexión con ClassicalInterval.Solution.
8. Continuación PDE y ensamblaje con la cota a priori de vida: concluir la
   divergencia de integral temporal de la norma del gradiente de velocidad.

## Bibliotecas consultadas (fuentes primarias; candidatas, no importadas)

- PDEAtlas, núcleo gaussiano, convolución con dato inicial y Duhamel:
  https://lean-dojo.github.io/PDEAtlas/Parabolic-Equations/Classical-Heat-Flow/
  La página documenta regularidad clásica para datos continuos acotados.
  No se ha certificado aún que contenga todas las estimaciones simultáneas
  H^m/W11/Linf/dotH^{m+1} que necesita nuestro punto fijo.
- Meyers–Serrin en abiertos arbitrarios, orden finito y 1<=p<infinito:
  https://github.com/lean-dojo/PDEAtlas/blob/main/PDE/Spaces/Sobolev/Approximation/Density/OpenDomain.lean
  Declaraciones revisadas: exists_smooth_approximation, dense_smooth,
  meyers_serrin. Densidad abstracta de suaves no equivale por sí sola a
  regularizar todas las componentes con el mismo molificador positivo.
- Versión actual PDEAtlas: Lean 4.36.0, comprobada en
  https://raw.githubusercontent.com/lean-dojo/PDEAtlas/main/lean-toolchain
  No cambiar EASLean 4.35.0 para importarlo. Fijar una revisión y auditar en
  entorno separado antes de plantear adaptación o migración.
- Otro candidato, OpenAI NavierStokesAndEuler:
  https://github.com/openai/NavierStokesAndEuler/blob/main/Euler/BaseEulerSobolev.lean
  El archivo revisado trabaja con una evolución local Euler y jets L2.
  Su interfaz no es una existencia genérica para Euler–alignment en R^n.
  Lean actual del repositorio consultado: 4.34.0-rc2; no compatible por mera
  importación con nuestro checkout. Reutilización por lemas a auditar.
- FluidLean:
  https://github.com/tristanbuckmaster/fluid_lean/blob/main/euler-blowup/README.md
  El resultado descrito es Euler incomprensible forzado en R^3. No tratarlo
  como un teorema listo para nuestro sistema compresible no local.

No se han añadido dependencias externas ni se han lanzado trabajos Slurm.
IFCA es el destino de las compilaciones de dependencias y comprobaciones
conjuntas largas; el portátil conserva desarrollo dirigido y correcciones.
Para continuar, recuperar primero DensityL1.lean y sus registros.
