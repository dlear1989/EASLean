import EASD.DensityGradientConvex
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open MeasureTheory EAS.MixedSobolev Filter
open scoped ENNReal Topology

namespace EAS.HomogeneousEmbedding
noncomputable section

/-- The Phi regularization is continuous, including at the zero vector. -/
theorem densityGradientPhi_continuous {n : ℕ} (δ : ℝ) :
    Continuous (densityGradientPhi (n := n) δ) := by
  unfold densityGradientPhi
  fun_prop

/-- Every Phi_delta of an integrable gradient is integrable; subtracting delta
in the definition is essential on the infinite-volume domain. -/
theorem densityGradientPhi_integrable {n : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    {g : Point n → Point n} (hg : Integrable g) :
    Integrable (fun x => densityGradientPhi δ (g x)) := by
  apply hg.norm.mono' ((densityGradientPhi_continuous δ).comp_aestronglyMeasurable hg.aestronglyMeasurable)
  exact Eventually.of_forall (fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (densityGradientPhi_nonneg δ (g x))]
    exact densityGradientPhi_le_norm hδ (g x))

/-- The spatial dominated-convergence step in the manuscript's W11 argument.
This applies to the actual gradient once its L1 membership is known. -/
theorem densityGradientPhi_integral_tendsto {n : ℕ} {g : Point n → Point n}
    (hg : Integrable g) {δ : ℕ → ℝ} (hδ : ∀ i, 0 ≤ δ i)
    (hlim : Tendsto δ atTop (nhds 0)) :
    Tendsto (fun i => ∫ x, densityGradientPhi (δ i) (g x)) atTop
      (nhds (∫ x, ‖g x‖)) := by
  apply tendsto_integral_of_dominated_convergence (fun x => ‖g x‖)
  · intro i
    exact (densityGradientPhi_continuous (δ i)).comp_aestronglyMeasurable hg.aestronglyMeasurable
  · exact hg.norm
  · intro i
    exact Eventually.of_forall (fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (densityGradientPhi_nonneg (δ i) (g x))]
      exact densityGradientPhi_le_norm (hδ i) (g x))
  · exact Eventually.of_forall (fun x => (densityGradientPhi_tendsto_zero (g x)).comp hlim)

/-- Uniform integrable domination for the time-dependent Phi energy term.
The spatial bound is pointwise in time and independent of delta. -/
theorem densityGradientPhi_integral_le {n : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    {g : Point n → Point n} (hg : Integrable g) :
    0 ≤ (∫ x, densityGradientPhi δ (g x)) ∧
      (∫ x, densityGradientPhi δ (g x)) ≤ ∫ x, ‖g x‖ := by
  constructor
  · exact integral_nonneg (fun x => densityGradientPhi_nonneg δ (g x))
  · exact integral_mono (densityGradientPhi_integrable hδ hg) hg.norm (fun x => densityGradientPhi_le_norm hδ (g x))

end
end EAS.HomogeneousEmbedding

#print axioms EAS.HomogeneousEmbedding.densityGradientPhi_continuous
#print axioms EAS.HomogeneousEmbedding.densityGradientPhi_integrable
#print axioms EAS.HomogeneousEmbedding.densityGradientPhi_integral_tendsto
#print axioms EAS.HomogeneousEmbedding.densityGradientPhi_integral_le
