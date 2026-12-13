import EAS.OriginFluxContinuity

namespace EAS.OriginClassicalFlux

open MeasureTheory Filter
open scoped NNReal Topology BoundedContinuousFunction

/-- Turn the bounded continuous derivative supplied by C_b^1 into a
Lipschitz bound, including for differences of two velocity fields. -/
theorem lipschitz {d : ℕ} {u : OriginSpace d → OriginSpace d}
    (Du : OriginSpace d →ᵇ (OriginSpace d →L[ℝ] OriginSpace d))
    (hDu : ∀ y, HasFDerivAt u (Du y) y) {K : ℝ≥0} (hK : ‖Du‖₊ ≤ K) :
    LipschitzWith K u := by
  apply lipschitzWith_of_nnnorm_fderiv_le (fun y => (hDu y).differentiableAt)
  intro y
  rw [(hDu y).fderiv]
  exact (Du.nnnorm_coe_le_nnnorm y).trans hK

/-- The actual singular origin flux is continuous under the classical
L1∩C_b density and C_b^1 velocity topology. Uniform derivative and density
bounds are supplied by compactness of the classical time interval. -/
theorem tendsto_classical {d : ℕ} {α : Type*} {l : Filter α} {σ M : ℝ} {K : ℝ≥0}
    (j : Fin (d + 1)) (hσ : 0 ≤ σ) (hdim : σ < (d : ℝ) + 1)
    (ρ : α → (OriginSpace d →ᵇ ℝ)) (ρ₀ : OriginSpace d →ᵇ ℝ)
    (u : α → OriginSpace d → OriginSpace d) (u₀ : OriginSpace d → OriginSpace d)
    (Du : α → (OriginSpace d →ᵇ (OriginSpace d →L[ℝ] OriginSpace d)))
    (Du₀ : OriginSpace d →ᵇ (OriginSpace d →L[ℝ] OriginSpace d))
    (hρ : ∀ a, Integrable (ρ a)) (hρ₀ : Integrable ρ₀)
    (hM : ∀ a, ‖ρ a‖ ≤ M) (hK : ∀ a, ‖Du a‖₊ ≤ K)
    (hDu : ∀ a y, HasFDerivAt (u a) (Du a y) y)
    (hDu₀ : ∀ y, HasFDerivAt u₀ (Du₀ y) y)
    (hz : ∀ a, u a 0 = 0) (hz₀ : u₀ 0 = 0)
    (hρlim : Tendsto ρ l (𝓝 ρ₀)) (hDulim : Tendsto Du l (𝓝 Du₀))
    (hL1lim : Tendsto (fun a => ∫ y, |ρ a y - ρ₀ y|) l (𝓝 0)) :
    Tendsto (fun a => EAS.OriginAssembly.coordinateFlux σ (ρ a) (u a) j) l
      (𝓝 (EAS.OriginAssembly.coordinateFlux σ ρ₀ u₀ j)) := by
  apply EAS.OriginFluxContinuity.tendsto_flux j hσ hdim
    (fun a => ρ a) u ρ₀ u₀ (fun a => ‖ρ a - ρ₀‖) (fun a => ‖Du a - Du₀‖₊)
    hρ hρ₀
  · intro a y
    exact ((ρ a).norm_coe_le_norm y).trans (hM a)
  · intro y
    exact ρ₀.norm_coe_le_norm y
  · intro a y
    exact (ρ a - ρ₀).norm_coe_le_norm y
  · intro a
    exact lipschitz (Du a) (hDu a) (hK a)
  · exact lipschitz Du₀ hDu₀ (le_refl _)
  · intro a
    apply lipschitz (Du a - Du₀) _ (le_refl _)
    intro y
    exact (hDu a y).sub (hDu₀ y)
  · exact hz
  · exact hz₀
  · simpa only [dist_eq_norm] using tendsto_iff_dist_tendsto_zero.mp hρlim
  · change Tendsto (fun a => ‖Du a - Du₀‖) l (𝓝 0)
    have heq : (fun a => ‖Du a - Du₀‖) = fun a => dist (Du a) Du₀ := by
      funext a
      exact (dist_eq_norm (Du a) Du₀).symm
    rw [heq]
    exact tendsto_iff_dist_tendsto_zero.mp hDulim
  · exact hL1lim

end EAS.OriginClassicalFlux

#print axioms EAS.OriginClassicalFlux.tendsto_classical
