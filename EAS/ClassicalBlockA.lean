import EAS.ClassicalOriginDensity
import EAS.ClassicalOriginVelocity
import EAS.CompactClassicalBounds
import EAS.ClassicalHessian

namespace EAS.ClassicalBlockA

open MeasureTheory Set Filter
open scoped NNReal Topology BoundedContinuousFunction

/-- Block A from classical fields and their actual PDEs. All origin
identities, cutoff errors, numerical uniform bounds and temporal source
regularity are derived. Propagated symmetry, density positivity and the
transverse sign are the explicit interfaces with blocks B and C. -/
theorem compression {d : ℕ} {σ T : ℝ} (hT : 0 ≤ T) (hσ : 0 < σ)
    (hdim : σ < (d : ℝ) + 1)
    (ρ : ℝ → (OriginSpace d →ᵇ ℝ))
    (Dρ : ℝ → (OriginSpace d →ᵇ (OriginSpace d →L[ℝ] ℝ)))
    (u : ℝ → (OriginSpace d →ᵇ OriginSpace d))
    (Du : ℝ → (OriginSpace d →ᵇ (OriginSpace d →L[ℝ] OriginSpace d)))
    (DDu : ℝ → EAS.BoundedClassicalHessian d)
    (hρm : Measurable (fun p : ℝ × OriginSpace d => ρ p.1 p.2))
    (hum : Measurable (fun p : ℝ × OriginSpace d => u p.1 p.2))
    (hρc : ContinuousOn ρ (Icc 0 T)) (hDρc : ContinuousOn Dρ (Icc 0 T))
    (huc : ContinuousOn u (Icc 0 T)) (hDuc : ContinuousOn Du (Icc 0 T))
    (hDDuc : ContinuousOn DDu (Icc 0 T))
    (hρ : ∀ s ∈ Icc 0 T, Integrable (ρ s))
    (hL1 : ∀ s ∈ Icc 0 T, Tendsto (fun z => ∫ y, |ρ z y - ρ s y|) (𝓝[Icc 0 T] s) (𝓝 0))
    (hDρ : ∀ s ∈ Icc 0 T, ∀ y, HasFDerivAt (ρ s) (Dρ s y) y)
    (hDu : ∀ s ∈ Icc 0 T, ∀ y, HasFDerivAt (u s) (Du s y) y)
    (hDDu : ∀ s ∈ Icc 0 T, ∀ y, HasFDerivAt (Du s) (DDu s y) y)
    (hDensityPDE : ∀ s ∈ Ioo 0 T, ∀ y, HasDerivAt (fun z => ρ z y)
      (EAS.ClassicalDensitySource.source ρ Dρ u Du (s, y)) s)
    (hVelocityPDE : ∀ s ∈ Ioo 0 T, ∀ x, HasDerivAt (fun z => (u z x) 0)
      (EAS.AlignmentTime.source σ ρ u Du x s) s)
    (hu0 : ∀ s ∈ Icc 0 T, u s 0 = 0)
    (heven : ∀ t ∈ Icc 0 T, ∀ j : Fin d, ∀ s,
      (u t (EAS.OriginLongitudinalFields.axis (-s))) j.succ =
        (u t (EAS.OriginLongitudinalFields.axis s)) j.succ)
    (hρpos : ∀ s ∈ Icc 0 T, ∀ᵐ y ∂volume, 0 ≤ ρ s y)
    (hout : ∀ s ∈ Ioo 0 T, ∀ j : Fin d, ∀ᵐ y ∂volume, 0 ≤ y j.succ * (u s y) j.succ)
    (hzero : EAS.ClassicalOriginVelocity.coefficient Du 0 + EAS.originConvolution σ (ρ 0) < 0) :
    T < 1 / (-(EAS.ClassicalOriginVelocity.coefficient Du 0 + EAS.originConvolution σ (ρ 0))) ∧
      0 < 1 + T * (EAS.ClassicalOriginVelocity.coefficient Du 0 + EAS.originConvolution σ (ρ 0)) ∧
      EAS.ClassicalOriginVelocity.coefficient Du T ≤
        EAS.ClassicalOriginVelocity.coefficient Du T + EAS.originConvolution σ (ρ T) ∧
      EAS.ClassicalOriginVelocity.coefficient Du T + EAS.originConvolution σ (ρ T) ≤
        (EAS.ClassicalOriginVelocity.coefficient Du 0 + EAS.originConvolution σ (ρ 0)) /
          (1 + T * (EAS.ClassicalOriginVelocity.coefficient Du 0 + EAS.originConvolution σ (ρ 0))) := by
  obtain ⟨bounds⟩ := EAS.CompactClassicalBounds.exists_uniformBounds ρ u Du
    hρm hum hρc huc hDuc hρ hL1 hDu hu0
  obtain ⟨J, hJ⟩ := EAS.CompactClassicalBounds.exists_uniform_norm_bound DDu hDDuc
  have hDens := EAS.ClassicalOriginDensity.regular hT hσ hdim ρ Dρ u Du bounds
    hρc hDρc huc hDuc hDρ hDu hL1 hDensityPDE
  have hVel := EAS.ClassicalOriginVelocity.regular hT hσ.le hdim ρ u Du (fun s => DDu s) bounds
    hρc huc hDuc hDu hDDu
    (fun s hs y => ((DDu s).norm_coe_le_norm y).trans (hJ s hs)) hL1 hDens.1 heven hVelocityPDE
  have hbpos (s : ℝ) (hs : s ∈ Icc 0 T) : 0 ≤ EAS.originConvolution σ (ρ s) :=
    EAS.originConvolution_nonneg (hρpos s hs)
  have htrans (s : ℝ) (hs : s ∈ Ioo 0 T) (j : Fin d) :
      0 ≤ EAS.OriginAssembly.coordinateFlux σ (ρ s) (u s) j.succ :=
    EAS.OriginCancellation.coordinate_integral_nonneg j.succ σ (u s) (ρ s)
      (hout s hs j) (hρpos s ⟨hs.1.le, hs.2.le⟩)
  have htime := EAS.OriginComparison.time_bound_of_coordinate_identities hT hσ.le
    hVel.1 hDens.1 hzero hVel.2 hDens.2
    (fun s hs => hbpos s ⟨hs.1.le, hs.2.le⟩) htrans
  exact ⟨htime.2, EAS.OriginComparison.compression_of_coordinate_identities hT hσ.le
    hVel.1 hDens.1 hzero hVel.2 hDens.2 hbpos htrans⟩

end EAS.ClassicalBlockA

#print axioms EAS.ClassicalBlockA.compression
