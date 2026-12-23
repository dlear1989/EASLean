import EASD.DensityCutoffSubsolution

open MeasureTheory EAS.MixedSobolev PDE
open scoped InnerProductSpace Gradient Topology

namespace EAS.HomogeneousEmbedding
noncomputable section

/-- The cutoff errors have precisely the O(1/R) drift and O(epsilon/R²)
structure used in the manuscript. This bound uses only the L1 field. -/
theorem density_cutoff_error_bound {n : ℕ} {ζ f : Point n → ℝ} {U : Point n → Point n}
    (hζ : ContDiff ℝ 2 ζ) (hU : Continuous U) (hf : Integrable f) (hf0 : ∀ x, 0 ≤ f x)
    (a b M ε : ℝ) (ha : 0 ≤ a) (hε : 0 ≤ ε)
    (hgrad : ∀ x, ‖fderiv ℝ ζ x‖ ≤ a) (hlap : ∀ x, |Laplacian.laplacian ζ x| ≤ b)
    (hvel : ∀ x, ‖U x‖ ≤ M) :
    (∫ x, f x*fderiv ℝ ζ x (U x)) + ε*(∫ x, f x*Laplacian.laplacian ζ x) ≤
      (a*M+ε*b)*(∫ x, f x) := by
  have hD : Continuous (fun x => fderiv ℝ ζ x (U x)) :=
    ((hζ.fderiv_right (m := 0) (by norm_num)).continuous).clm_apply hU
  have hL : Continuous (Laplacian.laplacian ζ) := (hζ.laplacian (k := 0) (by norm_num)).continuous
  have hd (x : Point n) : ‖fderiv ℝ ζ x (U x)‖ ≤ a*M := by
    exact ((fderiv ℝ ζ x).le_opNorm (U x)).trans
      (mul_le_mul (hgrad x) (hvel x) (norm_nonneg _) ha)
  have hiD := hf.mul_bdd hD.aestronglyMeasurable (Filter.Eventually.of_forall hd)
  have hiL := hf.mul_bdd hL.aestronglyMeasurable (Filter.Eventually.of_forall (fun x => by
    simpa only [Real.norm_eq_abs] using hlap x))
  have hBD : (∫ x, f x*fderiv ℝ ζ x (U x)) ≤ (a*M)*(∫ x, f x) := by
    rw [← integral_const_mul]
    apply integral_mono hiD (hf.const_mul (a*M))
    intro x
    have hh := (le_abs_self (fderiv ℝ ζ x (U x))).trans (by simpa only [Real.norm_eq_abs] using hd x)
    nlinarith only [mul_le_mul_of_nonneg_left hh (hf0 x)]
  have hBL : (∫ x, f x*Laplacian.laplacian ζ x) ≤ b*(∫ x, f x) := by
    rw [← integral_const_mul]
    apply integral_mono hiL (hf.const_mul b)
    intro x
    have hh := (le_abs_self _).trans (hlap x)
    nlinarith only [mul_le_mul_of_nonneg_left hh (hf0 x)]
  have he := add_le_add hBD (mul_le_mul_of_nonneg_left hBL hε)
  nlinarith only [he]

end
end EAS.HomogeneousEmbedding

#print axioms EAS.HomogeneousEmbedding.density_cutoff_error_bound
