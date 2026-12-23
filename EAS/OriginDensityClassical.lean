import EAS.OriginClassicalFlux
import EAS.OriginDensityEvolution

namespace EAS.OriginDensityClassical

open MeasureTheory Set Filter
open scoped NNReal Topology BoundedContinuousFunction

/-- Continuity of each physical coordinate flux on the classical interval,
including its endpoints, from the C_b^1 and L1 density topology. -/
theorem coordinate_continuousOn {d : ℕ} {σ T : ℝ}
    (ρ : ℝ → (OriginSpace d →ᵇ ℝ)) (u : ℝ → OriginSpace d → OriginSpace d)
    (Du : ℝ → (OriginSpace d →ᵇ (OriginSpace d →L[ℝ] OriginSpace d)))
    (bounds : EAS.OriginDensityEvolution.UniformBounds T (fun s => ρ s) u)
    (hσ : 0 ≤ σ) (hdim : σ < (d : ℝ) + 1)
    (hDu : ∀ s ∈ Icc 0 T, ∀ y, HasFDerivAt (u s) (Du s y) y)
    (hρc : ContinuousOn ρ (Icc 0 T)) (hDuc : ContinuousOn Du (Icc 0 T))
    (hL1 : ∀ s ∈ Icc 0 T, Tendsto (fun r => ∫ y, |ρ r y - ρ s y|)
      (𝓝[Icc 0 T] s) (𝓝 0)) (j : Fin (d + 1)) :
    ContinuousOn (fun s => EAS.OriginAssembly.coordinateFlux σ (ρ s) (u s) j) (Icc 0 T) := by
  rw [continuousOn_iff_continuous_domRestrict]
  apply continuous_iff_continuousAt.mpr
  intro s
  have hM0 : 0 ≤ bounds.densityBound :=
    (abs_nonneg (ρ s 0)).trans (bounds.density_bounded s s.property 0)
  have hM (r : Icc (0 : ℝ) T) : ‖ρ r‖ ≤ bounds.densityBound := by
    apply (BoundedContinuousFunction.norm_le hM0).mpr
    intro y
    simpa only [Real.norm_eq_abs] using bounds.density_bounded r r.property y
  have hK (r : Icc (0 : ℝ) T) : ‖Du r‖₊ ≤ bounds.velocityLipschitz := by
    change ‖Du r‖ ≤ (bounds.velocityLipschitz : ℝ)
    apply (BoundedContinuousFunction.norm_le bounds.velocityLipschitz.coe_nonneg).mpr
    intro y
    exact (hDu r r.property y).le_of_lipschitz (bounds.velocity_lipschitz r r.property)
  have hval : Tendsto (fun r : Icc (0 : ℝ) T => (r : ℝ)) (𝓝 s) (𝓝[Icc 0 T] (s : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨continuous_subtype_val.continuousAt,
      Filter.Eventually.of_forall (fun r => r.property)⟩
  exact EAS.OriginClassicalFlux.tendsto_classical j hσ hdim
    (fun r : Icc (0 : ℝ) T => ρ r) (ρ s)
    (fun r : Icc (0 : ℝ) T => u r) (u s)
    (fun r : Icc (0 : ℝ) T => Du r) (Du s)
    (fun r => bounds.density_integrable r r.property) (bounds.density_integrable s s.property)
    hM hK (fun r => hDu r r.property) (hDu s s.property)
    (fun r => bounds.velocity_zero r r.property) (bounds.velocity_zero s s.property)
    hρc.domRestrict.continuousAt hDuc.domRestrict.continuousAt ((hL1 s s.property).comp hval)

/-- The density convolution is C1 in the sense needed by the origin
comparison. Continuity of the singular flux is proved, not assumed.
The tested continuity equation remains the explicit PDE input. -/
theorem regular {d : ℕ} {σ T : ℝ} (hT : 0 ≤ T) (hσ : 0 < σ)
    (hdim : σ < (d : ℝ) + 1)
    (ρ : ℝ → (OriginSpace d →ᵇ ℝ)) (u : ℝ → OriginSpace d → OriginSpace d)
    (Du : ℝ → (OriginSpace d →ᵇ (OriginSpace d →L[ℝ] OriginSpace d)))
    (bounds : EAS.OriginDensityEvolution.UniformBounds T (fun s => ρ s) u)
    (hDu : ∀ s ∈ Icc 0 T, ∀ y, HasFDerivAt (u s) (Du s y) y)
    (hρc : ContinuousOn ρ (Icc 0 T)) (hDuc : ContinuousOn Du (Icc 0 T))
    (hL1 : ∀ s ∈ Icc 0 T, Tendsto (fun r => ∫ y, |ρ r y - ρ s y|)
      (𝓝[Icc 0 T] s) (𝓝 0))
    (hweak : ∀ r ∈ Icc 0 T, EAS.OriginWeakDensity.TestedContinuity r (fun s => ρ s) u) :
    ContinuousOn (fun s => EAS.originConvolution σ (ρ s)) (Icc 0 T) ∧
      ∀ s ∈ Ioo 0 T, HasDerivAt (fun s => EAS.originConvolution σ (ρ s))
        (-σ * ∑ j : Fin (d + 1), EAS.OriginAssembly.coordinateFlux σ (ρ s) (u s) j) s := by
  apply EAS.OriginDensityEvolution.regular hT hσ hdim bounds hweak
  apply continuousOn_const.mul
  exact continuousOn_finsetSum Finset.univ (fun j _ =>
    coordinate_continuousOn ρ u Du bounds hσ.le hdim hDu hρc hDuc hL1 j)

end EAS.OriginDensityClassical

#print axioms EAS.OriginDensityClassical.regular
