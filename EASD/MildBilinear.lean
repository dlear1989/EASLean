import EASD.MildIntegral
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace EAS.Mild
noncomputable section
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [CompleteSpace X]
variable {T ε B : ℝ}

namespace Kernel
variable (K : Kernel X ε B) (hT : 0 ≤ T)

def duhamel (u v : Path X T) : Path X T :=
  ⟨fun t => ∫ r in Ioc 0 T, K.integrand hT u v t r,
    (K.integral_continuous hT u v).comp continuous_subtype_val⟩

theorem duhamel_eq (u v : Path X T) (t : Icc (0:ℝ) T) :
    K.duhamel hT u v t = ∫ s in (0:ℝ)..t.val, K.op (t.val-s)
      (u (projIcc 0 T hT s)) (v (projIcc 0 T hT s)) := by
  change (∫ r in Ioc 0 T, (Iic t.val).indicator (K.lag hT u v t.val) r) = _
  rw [setIntegral_indicator measurableSet_Iic]
  have he : Ioc 0 T ∩ Iic t.val = Ioc 0 t.val := by
    ext x
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.trans t.property.2⟩,h.2⟩⟩
  rw [he,← intervalIntegral.integral_of_le t.property.1]
  have hh := intervalIntegral.integral_comp_sub_left (a := 0) (b := t.val)
    (K.lag hT u v t.val) t.val
  simpa only [sub_self,sub_zero,lag,sub_sub_cancel] using hh.symm

theorem duhamel_norm (u v : Path X T) :
    ‖K.duhamel hT u v‖ ≤ B * (T + 2 * Real.sqrt (T/ε)) * ‖u‖ * ‖v‖ := by
  have hb := K.coefficient
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro t
  have hh := norm_integral_le_of_norm_le
    (((weight_integrable T K.viscosity B).mul_const ‖u‖).mul_const ‖v‖)
    (f := K.integrand hT u v t) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      exact K.integrand_bound hT u v t r hr.1)
  rw [integral_mul_const,integral_mul_const,weight_integral hT K.viscosity B] at hh
  exact hh

theorem duhamel_sub (u v : Path X T) :
    K.duhamel hT u u - K.duhamel hT v v =
      K.duhamel hT (u-v) u + K.duhamel hT v (u-v) := by
  ext t
  change (∫ r in Ioc 0 T, K.integrand hT u u t r) -
    (∫ r in Ioc 0 T, K.integrand hT v v t r) =
    (∫ r in Ioc 0 T, K.integrand hT (u-v) u t r) +
    (∫ r in Ioc 0 T, K.integrand hT v (u-v) t r)
  rw [← integral_sub (K.integrand_integrable hT u u t) (K.integrand_integrable hT v v t),
    ← integral_add (K.integrand_integrable hT (u-v) u t) (K.integrand_integrable hT v (u-v) t)]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro r
  by_cases hr : r ∈ Iic t.val
  · simp only [integrand,indicator_of_mem hr,lag,ContinuousMap.sub_apply,map_sub,
      sub_apply]
    abel
  · simp [integrand,hr]

end Kernel

end
end EAS.Mild
#print axioms EAS.Mild.Kernel.duhamel_eq
#print axioms EAS.Mild.Kernel.duhamel_norm
#print axioms EAS.Mild.Kernel.duhamel_sub