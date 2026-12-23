import EASD.DensityGradientPhiPointwise
import Mathlib.Analysis.Calculus.MeanValue

open MeasureTheory EAS.MixedSobolev Filter
open scoped ENNReal Topology

namespace EAS.HomogeneousEmbedding
noncomputable section

/-- The Phi regularization is a contraction uniformly in positive delta. -/
theorem densityGradientPhi_lipschitz {n : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    LipschitzWith 1 (densityGradientPhi (n := n) δ) := by
  apply lipschitzWith_of_nnNorm_fderiv_le
    (fun z => (densityGradientPhi_hasFDerivAt hδ z).differentiableAt)
  intro z
  exact_mod_cast densityGradientPhi_deriv_norm_le hδ z

theorem densityGradientPhi_zero {n : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) :
    densityGradientPhi δ (0 : Point n) = 0 := by
  simp only [densityGradientPhi, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), zero_add, Real.sqrt_sq hδ, sub_self]

/-- The actual spatial Phi integral as a function of the L1 gradient class. -/
def densityPhiIntegral {n : ℕ} (δ : ℝ) (g : Lp (Point n) 1 (volume : Measure (Point n))) : ℝ :=
  ∫ x, densityGradientPhi δ (g x)

/-- Continuity of the Phi energy requires only continuity in L1 of the
actual gradient; no pointwise temporal domination is assumed. -/
theorem densityPhiIntegral_continuous {n : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    Continuous (densityPhiIntegral (n := n) δ) := by
  have hL := densityGradientPhi_lipschitz (n := n) hδ
  have h0 := densityGradientPhi_zero (n := n) hδ.le
  have hc := (MeasureTheory.continuous_integral (μ := (volume : Measure (Point n))) (G := ℝ)).comp
    (hL.continuous_compLp (p := 1) h0)
  convert hc using 1
  funext g
  apply integral_congr_ae
  exact (hL.coeFn_compLp h0 g).symm

/-- Uniform domination of Phi energy by the original gradient's L1 norm. -/
theorem densityPhiIntegral_le_norm {n : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (g : Lp (Point n) 1 (volume : Measure (Point n))) :
    0 ≤ densityPhiIntegral δ g ∧ densityPhiIntegral δ g ≤ ‖g‖ := by
  have hh := densityGradientPhi_integral_le hδ (L1.integrable_coeFn g)
  simpa only [densityPhiIntegral, L1.norm_eq_integral_norm] using hh

/-- Phi energy converges to the norm of the SAME gradient L1 class. -/
theorem densityPhiIntegral_tendsto_norm {n : ℕ}
    (g : Lp (Point n) 1 (volume : Measure (Point n))) {δ : ℕ → ℝ}
    (hδ : ∀ i, 0 ≤ δ i) (hlim : Tendsto δ atTop (nhds 0)) :
    Tendsto (fun i => densityPhiIntegral (δ i) g) atTop (nhds ‖g‖) := by
  have hh := densityGradientPhi_integral_tendsto (L1.integrable_coeFn g) hδ hlim
  simpa only [densityPhiIntegral, L1.norm_eq_integral_norm] using hh

end
end EAS.HomogeneousEmbedding

#print axioms EAS.HomogeneousEmbedding.densityGradientPhi_lipschitz
#print axioms EAS.HomogeneousEmbedding.densityGradientPhi_zero
#print axioms EAS.HomogeneousEmbedding.densityPhiIntegral_continuous
#print axioms EAS.HomogeneousEmbedding.densityPhiIntegral_le_norm
#print axioms EAS.HomogeneousEmbedding.densityPhiIntegral_tendsto_norm
