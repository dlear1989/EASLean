import SecondNear
import SecondSplit
namespace EAS.Second
open MeasureTheory Set Metric
open scoped NNReal
noncomputable section
variable {d : ℕ} {σ : ℝ} {M U : ℝ} {K H R : ℝ≥0}
local notation "X" => OriginSpace d

open AlignmentIntegrability

theorem gradient_term_bound {ρ v : X → ℝ} {D : X → X →L[ℝ] ℝ}
    (i : Fin (d+1)) (hs : 0 ≤ σ) (hd : σ < (d:ℝ)+1)
    (hi : Integrable ρ) (hm : ∀ a, |ρ a| ≤ M) (hu : ∀ a, |v a| ≤ U)
    (hr : LipschitzWith R ρ) (hk : LipschitzWith K v)
    (hv : ∀ x, HasFDerivAt v (D x) x) (hD : LipschitzWith H D) (x y : X) :
    |(∫ w, gradientTerm i σ ρ v x w) - ∫ w, gradientTerm i σ ρ v y w| ≤
      (((H:ℝ)*M + (K:ℝ)*R)*SingularConvolution.unitKernelMass d σ +
       ((σ+3)*(2*U)+K)*(∫ w, |ρ w|))*‖x-y‖ := by
  have hb (a w : X) : |v w - v a| ≤ 2*U :=
    (abs_sub _ _).trans ((add_le_add (hu w) (hu a)).trans_eq (two_mul _).symm)
  have hg (a : X) : Integrable (farG i σ ρ v a) := by
    have hc := hk.continuous
    unfold farG
    apply hi.bdd_mul (c:=2*U)
    · apply Measurable.aestronglyMeasurable
      unfold row tail cap
      fun_prop
    · filter_upwards with w
      rw [Real.norm_eq_abs,abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (row_le i hs _)).trans (hb a w)
  refine (split_bound hd hi (gradientTerm i σ ρ v) (farG i σ ρ v)
    (gradientTerm_integrable i hs hd hi hm hk) hg x y
    (((H:ℝ)*M+(K:ℝ)*R)*‖x-y‖) (((σ+3)*(2*U)+K)*‖x-y‖)
    (Filter.Eventually.of_forall (nearG_bound i hs hm hr hk hv hD x y)) ?_).trans (le_of_eq (by ring))
  intro w
  unfold farG
  rw [← sub_mul,abs_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  have he : |(v w - v x) - (v w - v y)| ≤ (K:ℝ)*‖x-y‖ := by
    rw [sub_sub_sub_cancel_left,abs_sub_comm]
    exact lip hk x y
  have h := product_sub (row_sub i hs (x-w) (y-w)) (hb x w) (row_le i hs (y-w)) he
  rw [sub_sub_sub_cancel_right] at h
  exact h.trans (le_of_eq (by ring))

end
end EAS.Second
#print axioms EAS.Second.gradient_term_bound
