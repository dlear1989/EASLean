import EAS.OriginFluxStability

namespace EAS.OriginFluxContinuity

open MeasureTheory Filter
open scoped NNReal Topology

/-- Continuity of the singular coordinate flux from the natural classical
norms: L1 and L∞ density convergence and Lipschitz convergence of velocity.
No fixed integrable majorant for the time-dependent density is assumed. -/
theorem tendsto_flux {d : ℕ} {α : Type*} {l : Filter α}
    {σ M M₀ : ℝ} {K K₀ : ℝ≥0}
    (j : Fin (d + 1)) (hσ : 0 ≤ σ) (hdim : σ < (d : ℝ) + 1)
    (ρ : α → OriginSpace d → ℝ) (u : α → OriginSpace d → OriginSpace d)
    (ρ₀ : OriginSpace d → ℝ) (u₀ : OriginSpace d → OriginSpace d)
    (MD : α → ℝ) (KD : α → ℝ≥0)
    (hρ : ∀ a, Integrable (ρ a)) (hρ₀ : Integrable ρ₀)
    (hM : ∀ a y, |ρ a y| ≤ M) (hM₀ : ∀ y, |ρ₀ y| ≤ M₀)
    (hMD : ∀ a y, |ρ a y - ρ₀ y| ≤ MD a)
    (hu : ∀ a, LipschitzWith K (u a)) (hu₀ : LipschitzWith K₀ u₀)
    (hKD : ∀ a, LipschitzWith (KD a) (fun y => u a y - u₀ y))
    (hz : ∀ a, u a 0 = 0) (hz₀ : u₀ 0 = 0)
    (hMDlim : Tendsto MD l (𝓝 0))
    (hKDlim : Tendsto (fun a => (KD a : ℝ)) l (𝓝 0))
    (hL1lim : Tendsto (fun a => ∫ y, |ρ a y - ρ₀ y|) l (𝓝 0)) :
    Tendsto (fun a => EAS.OriginAssembly.coordinateFlux σ (ρ a) (u a) j) l
      (𝓝 (EAS.OriginAssembly.coordinateFlux σ ρ₀ u₀ j)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero (fun _ => norm_nonneg _)
    (fun a => by
      simpa only [Real.norm_eq_abs] using EAS.OriginFluxStability.sub_bound j hσ hdim
        (hρ a) hρ₀ (hM a) hM₀ (hMD a) (hu a) hu₀ (hKD a) (hz a) hz₀)
  have hleft := ((hMDlim.mul_const (EAS.SingularConvolution.unitKernelMass d σ)).add hL1lim).const_mul (K : ℝ)
  have hright := hKDlim.mul_const
    (M₀ * EAS.SingularConvolution.unitKernelMass d σ + ∫ y, |ρ₀ y|)
  simpa only [mul_zero, zero_mul, add_zero, zero_add] using hleft.add hright

end EAS.OriginFluxContinuity

#print axioms EAS.OriginFluxContinuity.tendsto_flux
