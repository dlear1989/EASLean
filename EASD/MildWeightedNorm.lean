import EASD.MildDamping
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace EAS.Mild
noncomputable section
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
variable {T S a ε B : ℝ} (K : Kernel X ε B) (hT : 0 ≤ T) (hS : 0 ≤ S)
    (ha : 0 ≤ a) (he : a + S ≤ T)



omit [CompleteSpace X] in
theorem Kernel.damp_point (u v : Path X T) (a : ℝ) (t : Icc (0:ℝ) T)
    {r : ℝ} (hr : 0 < r) :
    ‖Real.exp (-a*t.val) • (K.integrand hT u (damp a v) t r +
      K.integrand hT (damp a v) u t r)‖ ≤ 2 * dampWeight ε B a r * ‖u‖ * ‖v‖ := by
  have hw := (K.op r).opNorm_nonneg.trans (K.bound r hr)
  by_cases ht : r ∈ Iic t.val
  · have hh : t.val-r ∈ Icc 0 T :=
      ⟨sub_nonneg.mpr ht,(sub_le_self _ hr.le).trans t.property.2⟩
    have hu := K.integrand_bound hT u v t r hr
    have hv := K.integrand_bound hT v u t r hr
    simp only [Kernel.integrand,indicator_of_mem ht,Kernel.lag,projIcc_of_mem hT hh,
      damp,ContinuousMap.coe_mk,map_smul,smul_apply] at hu hv ⊢
    rw [← smul_add,smul_smul,← Real.exp_add,show -a*t.val+a*(t.val-r) = -(a*r) by ring,
      norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le]
    apply (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hu hv))
      (Real.exp_pos _).le).trans
    unfold dampWeight
    exact le_of_eq (by ring)
  · simp only [Kernel.integrand,indicator_of_notMem ht,add_zero,smul_zero,norm_zero,dampWeight]
    positivity

theorem Kernel.damp_norm (u v : Path X T) {a : ℝ} (ha : 0 ≤ a)
    (hs : 2 * (∫ r in Ioc 0 T, dampWeight ε B a r) * ‖u‖ ≤ 1/2) :
    ‖damp (-a) (K.linearPart hT u (damp a v))‖ ≤ (1/2:ℝ) * ‖v‖ := by
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro t
  change ‖Real.exp (-a*t.val) • ((∫ r in Ioc 0 T, K.integrand hT u (damp a v) t r) +
    ∫ r in Ioc 0 T, K.integrand hT (damp a v) u t r)‖ ≤ _
  rw [← integral_add (K.integrand_integrable hT u (damp a v) t)
    (K.integrand_integrable hT (damp a v) u t),← integral_smul]
  apply (norm_integral_le_of_norm_le
    ((((K.damp_integrable T ha).const_mul 2).mul_const ‖u‖).mul_const ‖v‖) ?_).trans
  · rw [integral_mul_const,integral_mul_const,integral_const_mul]
    exact mul_le_mul_of_nonneg_right hs (norm_nonneg _)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  exact K.damp_point hT u v a t hr.1

end
end EAS.Mild
#print axioms EAS.Mild.Kernel.damp_point
#print axioms EAS.Mild.Kernel.damp_norm