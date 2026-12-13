import EAS.ClassicalContinuity
import EAS.OriginDensityClassical

namespace EAS.ClassicalOriginDensity

open MeasureTheory Set Filter
open scoped NNReal Topology BoundedContinuousFunction

/-- The density half of the origin identities, now obtained from the
classical continuity PDE and the actual C_b^1/L1 temporal topology.
No weak equation, cutoff-error estimate, origin identity or temporal
continuity of the singular flux is an additional hypothesis. -/
theorem regular {d : ℕ} {σ T : ℝ} (hT : 0 ≤ T) (hσ : 0 < σ)
    (hdim : σ < (d : ℝ) + 1)
    (ρ : ℝ → (OriginSpace d →ᵇ ℝ))
    (Dρ : ℝ → (OriginSpace d →ᵇ (OriginSpace d →L[ℝ] ℝ)))
    (u : ℝ → (OriginSpace d →ᵇ OriginSpace d))
    (Du : ℝ → (OriginSpace d →ᵇ (OriginSpace d →L[ℝ] OriginSpace d)))
    (bounds : EAS.OriginDensityEvolution.UniformBounds T (fun s => ρ s) (fun s => u s))
    (hρc : ContinuousOn ρ (Icc 0 T)) (hDρc : ContinuousOn Dρ (Icc 0 T))
    (huc : ContinuousOn u (Icc 0 T)) (hDuc : ContinuousOn Du (Icc 0 T))
    (hDρ : ∀ s ∈ Icc 0 T, ∀ y, HasFDerivAt (ρ s) (Dρ s y) y)
    (hDu : ∀ s ∈ Icc 0 T, ∀ y, HasFDerivAt (u s) (Du s y) y)
    (hL1 : ∀ s ∈ Icc 0 T, Tendsto (fun z => ∫ y, |ρ z y - ρ s y|) (𝓝[Icc 0 T] s) (𝓝 0))
    (hPDE : ∀ s ∈ Ioo 0 T, ∀ y, HasDerivAt (fun z => ρ z y)
      (EAS.ClassicalDensitySource.source ρ Dρ u Du (s, y)) s) :
    ContinuousOn (fun s => EAS.originConvolution σ (ρ s)) (Icc 0 T) ∧
      ∀ s ∈ Ioo 0 T, HasDerivAt (fun z => EAS.originConvolution σ (ρ z))
        (-σ * ∑ j : Fin (d + 1), EAS.OriginAssembly.coordinateFlux σ (ρ s) (u s) j) s :=
  EAS.OriginDensityClassical.regular hT hσ hdim ρ (fun s => u s) Du bounds hDu hρc hDuc hL1
    (EAS.ClassicalContinuity.tested_on hT ρ Dρ u Du hρc hDρc huc hDuc hDρ hDu hPDE)

end EAS.ClassicalOriginDensity

#print axioms EAS.ClassicalOriginDensity.regular
