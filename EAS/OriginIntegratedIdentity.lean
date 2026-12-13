import EAS.OriginConvolution
import EAS.OriginSpacetime
import EAS.OriginCutoffLimit

namespace EAS

open MeasureTheory Filter Set
open scoped Topology

/-- Remove both spatial cutoffs in the integrated continuity equation.
Endpoint convergence follows from the actual convolution integrability;
main-flux convergence follows from space-time absolute integrability.
The tested continuity equation and its two quantitative cutoff error
bounds are explicit analytic inputs, not assumed origin identities. -/
theorem origin_integrated_identity_of_truncated_continuity
    {d : ℕ} {σ t M₀ Mₜ A B : ℝ} (ht : 0 ≤ t)
    (ρ₀ ρₜ : OriginSpace d → ℝ) (F : ℝ × OriginSpace d → ℝ)
    {e r inner outer : ℕ → ℝ}
    (ep : ∀ k, 0 < e k) (rp : ∀ k, 0 < r k)
    (ez : Tendsto e atTop (𝓝 0)) (ri : Tendsto r atTop atTop)
    (hσ : 0 < σ) (hdim : σ < (d : ℝ) + 1)
    (hρ₀ : Integrable ρ₀) (hρₜ : Integrable ρₜ)
    (hM₀ : ∀ y, |ρ₀ y| ≤ M₀) (hMₜ : ∀ y, |ρₜ y| ≤ Mₜ)
    (hF : Integrable F ((volume.restrict (Ioc 0 t)).prod volume))
    (hzero : ∀ s, F (s, 0) = 0)
    (hi : ∀ᶠ k in atTop, |inner k| ≤ A * (e k) ^ ((d : ℝ) + 1 - σ))
    (ho : ∀ᶠ k in atTop, |outer k| ≤ B * (r k) ^ (-(σ + 1)))
    (htruncated : ∀ᶠ k in atTop,
      (∫ y : OriginSpace d, cutoffPair (ep k) (rp k) y * (‖y‖ ^ (-σ) * ρₜ y)) -
      (∫ y : OriginSpace d, cutoffPair (ep k) (rp k) y * (‖y‖ ^ (-σ) * ρ₀ y)) =
      (∫ s in (0 : ℝ)..t, ∫ y : OriginSpace d,
        cutoffPair (ep k) (rp k) y * F (s, y)) + inner k + outer k) :
    originConvolution σ ρₜ - originConvolution σ ρ₀ =
      ∫ s in (0 : ℝ)..t, ∫ y : OriginSpace d, F (s, y) := by
  have he : Tendsto e atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨ez, Filter.Eventually.of_forall ep⟩
  have hmain : Tendsto (fun k => ∫ s in (0 : ℝ)..t,
      ∫ y : OriginSpace d, cutoffPair (ep k) (rp k) y * F (s, y)) atTop
      (𝓝 (∫ s in (0 : ℝ)..t, ∫ y : OriginSpace d, F (s, y))) := by
    simp only [intervalIntegral.integral_of_le ht]
    exact origin_spacetime_truncation_limit ep rp ez ri hF hzero
  exact origin_remove_cutoffs hσ.le hdim he ri
    (origin_convolution_truncation ep rp ez ri hσ hdim hρ₀ hM₀)
    (origin_convolution_truncation ep rp ez ri hσ hdim hρₜ hMₜ)
    hmain hi ho htruncated

end EAS

#print axioms EAS.origin_integrated_identity_of_truncated_continuity
