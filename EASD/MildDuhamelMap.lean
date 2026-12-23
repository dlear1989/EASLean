import EASD.MildPersistence
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace EAS.Mild
noncomputable section
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
variable {T S a ε B : ℝ} (K : Kernel X ε B) (hT : 0 ≤ T) (hS : 0 ≤ S)
    (ha : 0 ≤ a) (he : a + S ≤ T)


def Kernel.duhamelCLM : Path X T →L[ℝ] Path X T →L[ℝ] Path X T := by
  let L : Path X T →ₗ[ℝ] Path X T →ₗ[ℝ] Path X T :=
    LinearMap.mk₂ ℝ (K.duhamel hT)
      (by
        intro u v w
        ext t
        change (∫ r in Ioc 0 T, K.integrand hT (u+v) w t r) =
          (∫ r in Ioc 0 T, K.integrand hT u w t r) + ∫ r in Ioc 0 T, K.integrand hT v w t r
        rw [← integral_add (K.integrand_integrable hT u w t) (K.integrand_integrable hT v w t)]
        apply integral_congr_ae
        exact Eventually.of_forall fun r => by
          by_cases h : r ∈ Iic t.val <;> simp [Kernel.integrand,Kernel.lag,h])
      (by
        intro c u w
        ext t
        simp only [Kernel.duhamel,ContinuousMap.coe_mk,ContinuousMap.smul_apply,← integral_smul]
        apply integral_congr_ae
        exact Eventually.of_forall fun r => by
          by_cases h : r ∈ Iic t.val <;> simp [Kernel.integrand,Kernel.lag,h])
      (by
        intro u v w
        ext t
        simp only [Kernel.duhamel,ContinuousMap.coe_mk,ContinuousMap.add_apply]
        rw [← integral_add (K.integrand_integrable hT u v t) (K.integrand_integrable hT u w t)]
        apply integral_congr_ae
        exact Eventually.of_forall fun r => by
          by_cases h : r ∈ Iic t.val <;> simp [Kernel.integrand,Kernel.lag,h])
      (by
        intro c u w
        ext t
        simp only [Kernel.duhamel,ContinuousMap.coe_mk,ContinuousMap.smul_apply,← integral_smul]
        apply integral_congr_ae
        exact Eventually.of_forall fun r => by
          by_cases h : r ∈ Iic t.val <;> simp [Kernel.integrand,Kernel.lag,h])
  exact LinearMap.mkContinuous₂ L _ (K.duhamel_norm hT)

theorem Kernel.duhamelCLM_apply (u v : Path X T) :
    K.duhamelCLM hT u v = K.duhamel hT u v := rfl

end
end EAS.Mild
#print axioms EAS.Mild.Kernel.duhamelCLM
#print axioms EAS.Mild.Kernel.duhamelCLM_apply