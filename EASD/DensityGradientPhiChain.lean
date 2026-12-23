import EASD.DensityGradientPhiHessian
import PDE.Analysis.Calculus.Composition
import Mathlib.Analysis.InnerProductSpace.Laplacian

open MeasureTheory EAS.MixedSobolev
open scoped InnerProductSpace

namespace EAS.HomogeneousEmbedding
noncomputable section

/-- Phi_delta is smooth everywhere for positive delta, including at z=0. -/
theorem densityGradientPhi_contDiff {n : ℕ} {δ : ℝ} (hδ : 0 < δ) {k : WithTop ℕ∞} :
    ContDiff ℝ k (densityGradientPhi (n := n) δ) := by
  have hp (z : Point n) : ‖z‖^2+δ^2 ≠ 0 := by
    have hh : 0 < ‖z‖^2+δ^2 := by nlinarith only [sq_nonneg ‖z‖, sq_pos_of_pos hδ]
    exact ne_of_gt hh
  exact (((contDiff_norm_sq ℝ).add contDiff_const).sqrt hp).sub contDiff_const

/-- Identification of the actual first derivative as a function. -/
theorem densityGradientPhi_fderiv {n : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    fderiv ℝ (densityGradientPhi (n := n) δ) = densityGradientPhiCLM δ := by
  funext z
  exact (densityGradientPhi_hasFDerivAt hδ z).fderiv

/-- The diagonal second directional chain rule separates the nonnegative
Hessian contribution from the curvature of the gradient field. -/
theorem densityGradientPhi_second_chain {n d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {g : Point d → Point n} {x : Point d} (hg : ContDiffAt ℝ 2 g x) (v : Point d) :
    fderiv ℝ (fun y => fderiv ℝ (densityGradientPhi δ ∘ g) y v) x v =
      densityGradientPhiHessian δ (g x) (fderiv ℝ g x v) (fderiv ℝ g x v) +
        densityGradientPhiCLM δ (g x) (fderiv ℝ (fun y => fderiv ℝ g y v) x v) := by
  rw [PDE.Analysis.fderiv_fderiv_comp_apply (densityGradientPhi_contDiff hδ).contDiffAt hg]
  rw [densityGradientPhi_fderiv hδ, (densityGradientPhiCLM_hasFDerivAt hδ (g x)).fderiv]

/-- Convexity yields the sign of the diffusion contribution in every spatial
direction. No formal Hessian or chain-rule identity is assumed. -/
theorem densityGradientPhi_second_chain_le {n d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {g : Point d → Point n} {x : Point d} (hg : ContDiffAt ℝ 2 g x) (v : Point d) :
    densityGradientPhiCLM δ (g x) (fderiv ℝ (fun y => fderiv ℝ g y v) x v) ≤
      fderiv ℝ (fun y => fderiv ℝ (densityGradientPhi δ ∘ g) y v) x v := by
  rw [densityGradientPhi_second_chain hδ hg v]
  exact le_add_of_nonneg_left (densityGradientPhiHessian_nonneg hδ _ _)

/-- The actual Laplacian is the sum of fixed-direction second derivatives. -/
theorem density_laplacian_eq_second_sum {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : Point d → F} {x : Point d}
    (hg : ContDiffAt ℝ 2 g x) :
    Laplacian.laplacian g x = ∑ i, fderiv ℝ
      (fun y => fderiv ℝ g y (stdOrthonormalBasis ℝ (Point d) i)) x
      (stdOrthonormalBasis ℝ (Point d) i) := by
  have hd := (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis g) x]
  apply Finset.sum_congr rfl
  intro i _
  rw [iteratedFDeriv_two_apply, fderiv_clm_apply hd (differentiableAt_const _)]
  simp

/-- The spatial chain rule gives the favorable sign of viscous diffusion. -/
theorem densityGradientPhi_laplacian_le {n d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {g : Point d → Point n} {x : Point d} (hg : ContDiffAt ℝ 2 g x) :
    densityGradientPhiCLM δ (g x) (Laplacian.laplacian g x) ≤
      Laplacian.laplacian (densityGradientPhi δ ∘ g) x := by
  rw [density_laplacian_eq_second_sum hg,
    density_laplacian_eq_second_sum ((densityGradientPhi_contDiff hδ).contDiffAt.comp x hg), map_sum]
  exact Finset.sum_le_sum (fun i _ => densityGradientPhi_second_chain_le hδ hg _)

/-- Time chain rule for Phi of the actual gradient curve. -/
theorem densityGradientPhi_time_chain {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {g : ℝ → Point n} {v : Point n} {t : ℝ} (hg : HasDerivAt g v t) :
    HasDerivAt (fun s => densityGradientPhi δ (g s)) (densityGradientPhiCLM δ (g t) v) t :=
  (densityGradientPhi_hasFDerivAt hδ (g t)).comp_hasDerivAt t hg

/-- The full transport-diffusion chain inequality for a gradient field.
The PDE right side can now be substituted without assuming a Phi equation. -/
theorem densityGradientPhi_transport_diffusion {n d : ℕ} {δ ε : ℝ}
    (hδ : 0 < δ) (hε : 0 ≤ ε) {g : ℝ → Point d → Point n} {t : ℝ} {x : Point d}
    {v : Point n} (u : Point d) (hg : ContDiffAt ℝ 2 (g t) x)
    (ht : HasDerivAt (fun s => g s x) v t) :
    deriv (fun s => densityGradientPhi δ (g s x)) t +
      fderiv ℝ (densityGradientPhi δ ∘ g t) x u -
      ε * Laplacian.laplacian (densityGradientPhi δ ∘ g t) x ≤
      densityGradientPhiCLM δ (g t x)
        (v + fderiv ℝ (g t) x u - ε • Laplacian.laplacian (g t) x) := by
  have htime := (densityGradientPhi_time_chain hδ ht).deriv
  have hspace := (densityGradientPhi_hasFDerivAt hδ (g t x)).comp x
    (hg.differentiableAt (by norm_num)).hasFDerivAt
  have hdiff := mul_le_mul_of_nonneg_left (densityGradientPhi_laplacian_le hδ hg) hε
  rw [htime, hspace.fderiv]
  simp only [ContinuousLinearMap.comp_apply, map_sub, map_add, map_smul, smul_eq_mul]
  linarith only [hdiff]

/-- The divergence correction is uniformly dominated by Phi itself. -/
theorem densityGradientPhi_remainder_abs_le {n : ℕ} {δ : ℝ} (hδ : 0 < δ) (z : Point n) :
    |densityGradientPhi δ z - ‖z‖^2 / Real.sqrt (‖z‖^2+δ^2)| ≤ densityGradientPhi δ z := by
  have hs := densityGradientPhi_den_pos hδ z
  have hd : δ / Real.sqrt (‖z‖^2+δ^2) ≤ 1 :=
    (div_le_one hs).2 (Real.le_sqrt_of_sq_le (by nlinarith only [sq_nonneg ‖z‖]))
  rw [densityGradientPhi_remainder hδ z, abs_mul, abs_neg, abs_div,
    abs_of_pos hδ, abs_of_pos hs, abs_of_nonneg (densityGradientPhi_nonneg δ z)]
  exact mul_le_of_le_one_left (densityGradientPhi_nonneg δ z) hd

/-- The physical Hessian-source term uses the delta-uniform contraction. -/
theorem densityGradientPhiCLM_apply_abs_le {n : ℕ} {δ : ℝ} (hδ : 0 < δ) (z c : Point n) :
    |densityGradientPhiCLM δ z c| ≤ ‖c‖ := by
  have hd := densityGradientPhi_deriv_norm_le hδ z
  rw [(densityGradientPhi_hasFDerivAt hδ z).fderiv] at hd
  have hh := (densityGradientPhiCLM δ z).le_opNorm c
  simpa only [Real.norm_eq_abs] using hh.trans (mul_le_of_le_one_left (norm_nonneg c) hd)

end
end EAS.HomogeneousEmbedding

#print axioms EAS.HomogeneousEmbedding.densityGradientPhi_contDiff
#print axioms EAS.HomogeneousEmbedding.densityGradientPhi_fderiv
#print axioms EAS.HomogeneousEmbedding.densityGradientPhi_second_chain
#print axioms EAS.HomogeneousEmbedding.densityGradientPhi_second_chain_le

#print axioms EAS.HomogeneousEmbedding.density_laplacian_eq_second_sum
#print axioms EAS.HomogeneousEmbedding.densityGradientPhi_laplacian_le

#print axioms EAS.HomogeneousEmbedding.densityGradientPhi_time_chain
#print axioms EAS.HomogeneousEmbedding.densityGradientPhi_transport_diffusion

#print axioms EAS.HomogeneousEmbedding.densityGradientPhi_remainder_abs_le
#print axioms EAS.HomogeneousEmbedding.densityGradientPhiCLM_apply_abs_le
