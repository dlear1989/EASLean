import EAS.ClassicalInterval
import EAS.ReflectionCalculus

noncomputable section

namespace EAS.ClassicalReflectionFields

open MeasureTheory Set Filter
open scoped NNReal Topology BoundedContinuousFunction

noncomputable def coordinateMap {d : ℕ} (j : Fin (d + 1)) :
    C(OriginSpace d, OriginSpace d) :=
  ⟨EAS.reflectCoord j, (EAS.reflectCoord_isometry j).continuous⟩

noncomputable def pull {d : ℕ} {F : Type*} [PseudoMetricSpace F]
    (j : Fin (d + 1)) (f : OriginSpace d →ᵇ F) : OriginSpace d →ᵇ F :=
  f.compContinuous (coordinateMap j)

noncomputable def precompose {d : ℕ} (j : Fin (d + 1))
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    (OriginSpace d →L[ℝ] F) →L[ℝ] (OriginSpace d →L[ℝ] F) :=
  (ContinuousLinearMap.compL ℝ (OriginSpace d) (OriginSpace d) F).flip
    (EAS.ReflectionCalculus.linear j)

noncomputable def conjugate {d : ℕ} (j : Fin (d + 1)) :
    (OriginSpace d →L[ℝ] OriginSpace d) →L[ℝ] (OriginSpace d →L[ℝ] OriginSpace d) :=
  (ContinuousLinearMap.compL ℝ (OriginSpace d) (OriginSpace d) (OriginSpace d)
    (EAS.ReflectionCalculus.linear j)).comp (precompose j (OriginSpace d))

-- Use the norm-induced topology chosen by BoundedClassicalHessian.
local instance hessianTopology (d : ℕ) : TopologicalSpace (EAS.ClassicalHessian d) :=
  (@NormedAddCommGroup.toSeminormedAddCommGroup (EAS.ClassicalHessian d) inferInstance).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

local instance hessianAddCommMonoid (d : ℕ) : AddCommMonoid (EAS.ClassicalHessian d) :=
  (@NormedAddCommGroup.toSeminormedAddCommGroup (EAS.ClassicalHessian d) inferInstance).toAddCommMonoid

local instance hessianModule (d : ℕ) : Module ℝ (EAS.ClassicalHessian d) :=
  (inferInstance : NormedSpace ℝ (EAS.ClassicalHessian d)).toModule

noncomputable def conjugateSecond {d : ℕ} (j : Fin (d + 1)) :
    EAS.ClassicalHessian d →L[ℝ] EAS.ClassicalHessian d :=
  (ContinuousLinearMap.compL ℝ (OriginSpace d) (OriginSpace d →L[ℝ] OriginSpace d)
    (OriginSpace d →L[ℝ] OriginSpace d) (conjugate j)).comp
      (precompose j (OriginSpace d →L[ℝ] OriginSpace d))

noncomputable def pushSecond {d : ℕ} (j : Fin (d + 1)) :
    EAS.BoundedClassicalHessian d → EAS.BoundedClassicalHessian d :=
  BoundedContinuousFunction.comp (conjugateSecond j) (conjugateSecond j).lipschitzWith

/-- Reflection preserves all the classical spatial norms and actual
spatial derivatives used by the compact-interval solution interface. -/
noncomputable def fields {d : ℕ} {T : ℝ} (j : Fin (d + 1))
    (f : EAS.ClassicalInterval.Fields d T) : EAS.ClassicalInterval.Fields d T where
  density t := pull j (f.density t)
  densityDeriv t := (precompose j ℝ).compLeftContinuousBounded _ (pull j (f.densityDeriv t))
  velocity t := (EAS.ReflectionCalculus.linear j).compLeftContinuousBounded _ (pull j (f.velocity t))
  velocityDeriv t := (conjugate j).compLeftContinuousBounded _ (pull j (f.velocityDeriv t))
  velocitySecond t := pushSecond j (pull j (f.velocitySecond t))
  density_continuous := (BoundedContinuousFunction.continuous_compContinuous _).comp f.density_continuous
  densityDeriv_continuous := (precompose j ℝ).compLeftContinuousBounded _ |>.continuous.comp
    ((BoundedContinuousFunction.continuous_compContinuous _).comp f.densityDeriv_continuous)
  velocity_continuous := (EAS.ReflectionCalculus.linear j).compLeftContinuousBounded _ |>.continuous.comp
    ((BoundedContinuousFunction.continuous_compContinuous _).comp f.velocity_continuous)
  velocityDeriv_continuous := (conjugate j).compLeftContinuousBounded _ |>.continuous.comp
    ((BoundedContinuousFunction.continuous_compContinuous _).comp f.velocityDeriv_continuous)
  velocitySecond_continuous := (BoundedContinuousFunction.continuous_comp (conjugateSecond j).lipschitzWith).comp
    ((BoundedContinuousFunction.continuous_compContinuous _).comp f.velocitySecond_continuous)
  density_integrable t :=
    ((EAS.ReflectedIntegration.reflection_measurePreserving j).integrable_comp_emb
      (EAS.ReflectedIntegration.reflection j).toHomeomorph.measurableEmbedding).mpr (f.density_integrable t)
  density_L1_continuous t := by
    have heq (r : Icc (0 : ℝ) T) :
        (∫ y, |pull j (f.density r) y - pull j (f.density t) y|) =
          ∫ y, |f.density r y - f.density t y| :=
      (EAS.ReflectedIntegration.reflection_measurePreserving j).integral_comp
        (EAS.ReflectedIntegration.reflection j).toHomeomorph.measurableEmbedding
        (fun y => |f.density r y - f.density t y|)
    simpa only [heq] using f.density_L1_continuous t
  density_hasFDerivAt t y := EAS.ReflectionCalculus.scalar_hasFDerivAt j _ _ y
    (f.density_hasFDerivAt t (EAS.reflectCoord j y))
  velocity_hasFDerivAt t y := EAS.ReflectionCalculus.vector_hasFDerivAt j _ _ y
    (f.velocity_hasFDerivAt t (EAS.reflectCoord j y))
  velocityDeriv_hasFDerivAt t y :=
    (conjugate j).hasFDerivAt.comp y
      ((f.velocityDeriv_hasFDerivAt t (EAS.reflectCoord j y)).comp y
        (EAS.ReflectionCalculus.linear j).hasFDerivAt)

end EAS.ClassicalReflectionFields

#print axioms EAS.ClassicalReflectionFields.fields
