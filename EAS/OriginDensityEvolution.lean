import EAS.OriginDensityIdentity

namespace EAS.OriginDensityEvolution

open MeasureTheory Set
open scoped NNReal

/-- Uniform spatial bounds on a compact classical interval. These are
bounds and measurability assumptions, not the origin evolution identities. -/
structure UniformBounds {d : ℕ} (T : ℝ)
    (ρ : ℝ → OriginSpace d → ℝ) (u : ℝ → OriginSpace d → OriginSpace d) where
  densityBound : ℝ
  massBound : ℝ
  velocityBound : ℝ
  velocityLipschitz : ℝ≥0
  density_measurable : Measurable (fun p : ℝ × OriginSpace d => ρ p.1 p.2)
  velocity_measurable : Measurable (fun p : ℝ × OriginSpace d => u p.1 p.2)
  density_integrable : ∀ s ∈ Icc 0 T, Integrable (ρ s)
  density_bounded : ∀ s ∈ Icc 0 T, ∀ y, |ρ s y| ≤ densityBound
  mass_bounded : ∀ s ∈ Icc 0 T, (∫ y, |ρ s y|) ≤ massBound
  velocity_lipschitz : ∀ s ∈ Icc 0 T, LipschitzWith velocityLipschitz (u s)
  velocity_zero : ∀ s ∈ Icc 0 T, u s 0 = 0
  velocity_bounded : ∀ s ∈ Icc 0 T, ∀ y, ‖u s y‖ ≤ velocityBound

/-- Supply the integrated density identity on every subinterval using
only the weak continuity equation and uniform physical bounds. -/
theorem integrated_on {d : ℕ} {σ T : ℝ}
    {ρ : ℝ → OriginSpace d → ℝ} {u : ℝ → OriginSpace d → OriginSpace d}
    (hσ : 0 < σ) (hdim : σ < (d : ℝ) + 1)
    (bounds : UniformBounds T ρ u)
    (hweak : ∀ r ∈ Icc 0 T, EAS.OriginWeakDensity.TestedContinuity r ρ u) :
    ∀ r ∈ Icc 0 T, EAS.originConvolution σ (ρ r) - EAS.originConvolution σ (ρ 0) =
      ∫ s in (0 : ℝ)..r, -σ * ∑ j : Fin (d + 1), EAS.OriginAssembly.coordinateFlux σ (ρ s) (u s) j := by
  intro r hr
  have hsub : Icc (0 : ℝ) r ⊆ Icc 0 T := fun _ hs => ⟨hs.1, hs.2.trans hr.2⟩
  exact EAS.OriginDensityIdentity.integrated hr.1 hσ hdim bounds.density_measurable
    bounds.velocity_measurable (fun s hs => bounds.density_integrable s (hsub hs))
    (fun s hs => bounds.density_bounded s (hsub hs))
    (fun s hs => bounds.mass_bounded s (hsub hs))
    (fun s hs => bounds.velocity_lipschitz s (hsub hs))
    (fun s hs => bounds.velocity_zero s (hsub hs))
    (fun s hs => bounds.velocity_bounded s (hsub hs)) (hweak r hr)

/-- The density identity gives the derivative of b once continuity of
its physical flux has been supplied, for example by OriginFluxContinuity. -/
theorem regular {d : ℕ} {σ T : ℝ}
    {ρ : ℝ → OriginSpace d → ℝ} {u : ℝ → OriginSpace d → OriginSpace d}
    (hT : 0 ≤ T) (hσ : 0 < σ) (hdim : σ < (d : ℝ) + 1)
    (bounds : UniformBounds T ρ u)
    (hweak : ∀ r ∈ Icc 0 T, EAS.OriginWeakDensity.TestedContinuity r ρ u)
    (hflux : ContinuousOn (fun s => -σ * ∑ j : Fin (d + 1),
      EAS.OriginAssembly.coordinateFlux σ (ρ s) (u s) j) (Icc 0 T)) :
    ContinuousOn (fun s => EAS.originConvolution σ (ρ s)) (Icc 0 T) ∧
      ∀ s ∈ Ioo 0 T, HasDerivAt (fun s => EAS.originConvolution σ (ρ s))
        (-σ * ∑ j : Fin (d + 1), EAS.OriginAssembly.coordinateFlux σ (ρ s) (u s) j) s :=
  EAS.origin_regular_of_integrated_flux hT hflux (integrated_on hσ hdim bounds hweak)

/-- Block A comparison with the density evolution now derived from its
weak PDE. The longitudinal velocity identity and transverse sign remain
explicit inputs, as does continuity of the actual density flux. -/
theorem compression {d : ℕ} {σ T : ℝ}
    {ρ : ℝ → OriginSpace d → ℝ} {u : ℝ → OriginSpace d → OriginSpace d}
    (hT : 0 ≤ T) (hσ : 0 < σ) (hdim : σ < (d : ℝ) + 1)
    (bounds : UniformBounds T ρ u)
    (hweak : ∀ r ∈ Icc 0 T, EAS.OriginWeakDensity.TestedContinuity r ρ u)
    (a : ℝ → ℝ) (ha : ContinuousOn a (Icc 0 T))
    (hρ : ∀ s ∈ Icc 0 T, ∀ᵐ y ∂volume, 0 ≤ ρ s y)
    (hout : ∀ s ∈ Ioo 0 T, ∀ j : Fin d, ∀ᵐ y ∂volume, 0 ≤ y j.succ * (u s y) j.succ)
    (hzero : a 0 + EAS.originConvolution σ (ρ 0) < 0)
    (hda : ∀ s ∈ Ioo 0 T, HasDerivAt a (-(a s)^2 - EAS.originConvolution σ (ρ s) * a s +
      σ * EAS.OriginAssembly.coordinateFlux σ (ρ s) (u s) 0) s)
    (hflux : ContinuousOn (fun s => -σ * ∑ j : Fin (d + 1),
      EAS.OriginAssembly.coordinateFlux σ (ρ s) (u s) j) (Icc 0 T)) :
    T < 1 / (-(a 0 + EAS.originConvolution σ (ρ 0))) ∧
      0 < 1 + T * (a 0 + EAS.originConvolution σ (ρ 0)) ∧
      a T ≤ a T + EAS.originConvolution σ (ρ T) ∧
      a T + EAS.originConvolution σ (ρ T) ≤
        (a 0 + EAS.originConvolution σ (ρ 0)) / (1 + T * (a 0 + EAS.originConvolution σ (ρ 0))) :=
  EAS.OriginAssembly.compression_of_integrated_origin_equations hT hσ.le ρ u a ha hρ hout hzero
    hda hflux (integrated_on hσ hdim bounds hweak)

end EAS.OriginDensityEvolution

#print axioms EAS.OriginDensityEvolution.regular
#print axioms EAS.OriginDensityEvolution.compression
