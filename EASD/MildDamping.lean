import EASD.MildDerivative
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace EAS.Mild
noncomputable section
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
variable {T S a ε B : ℝ} (K : Kernel X ε B) (hT : 0 ≤ T) (hS : 0 ≤ S)
    (ha : 0 ≤ a) (he : a + S ≤ T)



def dampWeight (ε B a r : ℝ) := Real.exp (-(a*r)) * weight ε B r

omit [CompleteSpace X] in
include K in
theorem Kernel.damp_le {a r : ℝ} (ha : 0 ≤ a) (hr : 0 < r) :
    ‖dampWeight ε B a r‖ ≤ weight ε B r := by
  have hw := (K.op r).opNorm_nonneg.trans (K.bound r hr)
  unfold dampWeight
  rw [Real.norm_of_nonneg (by positivity)]
  exact mul_le_of_le_one_left hw (Real.exp_le_one_iff.mpr (by nlinarith))

omit [CompleteSpace X] in
include K in
theorem Kernel.damp_integrable (T : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    IntegrableOn (dampWeight ε B a) (Ioc 0 T) := by
  have hi := weight_integrable T K.viscosity B
  apply hi.mono'
  · exact (show Continuous (fun r : ℝ => Real.exp (-(a*r))) by fun_prop).aestronglyMeasurable.mul
      hi.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  exact K.damp_le ha hr.1

omit [CompleteSpace X] in
include K in
theorem Kernel.damp_small (T M : ℝ) :
    ∃ a : ℝ, 0 ≤ a ∧ 2 * (∫ r in Ioc 0 T, dampWeight ε B a r) * M ≤ 1/2 := by
  have hh : Tendsto (fun j : ℕ => ∫ r in Ioc 0 T, dampWeight ε B j r) atTop (𝓝 0) := by
    have hc := tendsto_integral_of_dominated_convergence
      (μ := volume.restrict (Ioc 0 T)) (F := fun j : ℕ => dampWeight ε B j)
      (f := fun _ => 0) (weight ε B)
      (fun j => (K.damp_integrable T (Nat.cast_nonneg j)).aestronglyMeasurable)
      (weight_integrable T K.viscosity B) (fun j => by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
        exact K.damp_le (Nat.cast_nonneg j) hr.1) (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
        have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_mul_const hr.1)
        simpa only [zero_mul,Function.comp_def,dampWeight] using h.mul_const (weight ε B r))
    simpa using hc
  have hg := (hh.const_mul 2).mul_const M
  obtain ⟨j,hj⟩ := (hg.eventually (gt_mem_nhds (show (2:ℝ)*0*M < 1/2 by norm_num))).exists
  exact ⟨j,Nat.cast_nonneg _,le_of_lt hj⟩

end
end EAS.Mild
#print axioms EAS.Mild.dampWeight
#print axioms EAS.Mild.Kernel.damp_le
#print axioms EAS.Mild.Kernel.damp_integrable
#print axioms EAS.Mild.Kernel.damp_small