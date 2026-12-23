import EASD.LifeDamp
open MeasureTheory Set
namespace EAS.Mild
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- At fixed spatial position treat the transport coefficient as a bounded
matrix. No spatial integrability of the evolving velocity is needed. -/
theorem point_energy {T t B : ℝ} (hB : 0 ≤ B)
    {v a : ℝ → E} {D : ℝ → E →L[ℝ] E} (hv : Continuous v) (ha : Continuous a)
    (hb : ∀ s ∈ Icc 0 T, ‖D s‖ ≤ B)
    (hd : ∀ s ∈ Ioo 0 T, HasDerivAt v (-D s (v s) + a s) s) (ht : t ∈ Icc 0 T) :
    ‖v t‖^2 ≤ Real.exp ((2*B+1)*T) * (‖v 0‖^2 + ∫ s in Ioc 0 T, ‖a s‖^2) := by
  let C := 2*B+1
  let W := fun s => Real.exp (-(C*s))
  let g := fun s => ‖a s‖^2
  let Y := fun s => W s * ‖v s‖^2 - accum g s
  have hg : Continuous g := ha.norm.pow 2
  have hc : Continuous Y := ((show Continuous W by unfold W; fun_prop).mul
    (hv.norm.pow 2)).sub (continuous_iff_continuousAt.mpr fun s => (accum_dt hg s).continuousAt)
  have he (s) (j : s ∈ interior (Icc 0 T)) :
      HasDerivAt Y (W s * (-C) * ‖v s‖^2 + W s *
        (2 * inner ℝ (v s) (-D s (v s) + a s)) - g s) s := by
    rw [interior_Icc] at j
    have hw : HasDerivAt W (W s * (-C)) s := by
      simpa [W] using (((hasDerivAt_id' s).const_mul C).neg.exp)
    exact (hw.mul (hd s j).norm_sq).sub (accum_dt hg s)
  have hC : 0 ≤ C := by unfold C; positivity
  have hy : AntitoneOn Y (Icc 0 T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hc.continuousOn
      (fun s j => (he s j).differentiableAt.differentiableWithinAt)
    intro s j
    rw [(he s j).deriv]
    have hj := interior_subset j
    have hw : W s ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hC hj.1))
    have h0 : 0 ≤ W s := (Real.exp_pos _).le
    have hh : ‖-D s (v s)‖ ≤ B * ‖v s‖ := by
      rw [norm_neg]
      exact ((D s).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hb s hj) (norm_nonneg _))
    have hi := (real_inner_le_norm (v s) (-D s (v s) + a s)).trans
      (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
        (add_le_add_left hh _)) (norm_nonneg _))
    have he' : 2 * inner ℝ (v s) (-D s (v s) + a s) ≤ C * ‖v s‖^2 + g s := by
      unfold C g
      nlinarith [sq_nonneg (‖v s‖ - ‖a s‖)]
    linarith only [mul_le_mul_of_nonneg_left he' h0,
      mul_le_mul_of_nonneg_right hw (show 0 ≤ g s from sq_nonneg _)]
  have he' : W t * ‖v t‖^2 - accum g t ≤ ‖v 0‖^2 := by
    simpa [Y,W,accum] using hy (left_mem_Icc.mpr (ht.1.trans ht.2)) ht ht.1
  have hm : accum g t ≤ ∫ s in Ioc 0 T, g s := by
    rw [accum,intervalIntegral.integral_of_le ht.1]
    exact setIntegral_mono_set (hg.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (Filter.Eventually.of_forall fun _ => sq_nonneg _) (Filter.Eventually.of_forall
        fun _ h => Ioc_subset_Ioc_right ht.2 h)
  unfold W at he'
  rw [Real.exp_neg,sub_le_iff_le_add,inv_mul_le_iff₀ (Real.exp_pos _)] at he'
  apply he'.trans
  exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hC))
    (add_le_add_right hm _) (add_nonneg (sq_nonneg _) (intervalIntegral.integral_nonneg ht.1
      fun _ _ => sq_nonneg _)) (Real.exp_pos _).le
end
end EAS.Mild
#print axioms EAS.Mild.point_energy
