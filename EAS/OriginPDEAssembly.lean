import EAS.OriginDensityClassical
import EAS.OriginAnalyticSource
import EAS.OriginSourceLipschitz

namespace EAS.OriginPDEAssembly

open MeasureTheory Set Metric Filter
open scoped NNReal Topology BoundedContinuousFunction

/-- Assemble the origin comparison from time-integrated velocity and
weak density equations. The density cutoff estimates, integrated b
identity and continuity of its flux are no longer assumptions.
The spatial source derivative/Lipschitz hypotheses can be supplied by
OriginAnalyticSource and OriginSourceLipschitz; the remaining temporal
velocity inputs and transverse sign are kept explicit. -/
theorem compression {d : ℕ} {σ T r L : ℝ} (hT : 0 ≤ T) (hσ : 0 < σ)
    (hdim : σ < (d : ℝ) + 1) (hr : 0 < r)
    (ρ : ℝ → (OriginSpace d →ᵇ ℝ)) (u : ℝ → OriginSpace d → OriginSpace d)
    (Du : ℝ → (OriginSpace d →ᵇ (OriginSpace d →L[ℝ] OriginSpace d)))
    (bounds : EAS.OriginDensityEvolution.UniformBounds T (fun s => ρ s) u)
    (hDu : ∀ s ∈ Icc 0 T, ∀ y, HasFDerivAt (u s) (Du s y) y)
    (hρc : ContinuousOn ρ (Icc 0 T)) (hDuc : ContinuousOn Du (Icc 0 T))
    (hL1 : ∀ s ∈ Icc 0 T, Tendsto (fun z => ∫ y, |ρ z y - ρ s y|) (𝓝[Icc 0 T] s) (𝓝 0))
    (hweak : ∀ z ∈ Icc 0 T, EAS.OriginWeakDensity.TestedContinuity z (fun s => ρ s) u)
    (a : ℝ → ℝ) (ha : ContinuousOn a (Icc 0 T)) (F : ℝ → ℝ → ℝ)
    (hV : ∀ s ∈ Icc 0 T, HasDerivAt (EAS.OriginAssembly.axisVelocity u s) (a s) 0)
    (hF : ∀ x ∈ ball (0 : ℝ) r, ContinuousOn (F x) (Icc 0 T))
    (hLip : ∀ s ∈ Icc 0 T,
      LipschitzOnWith (Real.nnabs L) (fun x => F x s) (ball 0 r))
    (hD : ∀ s ∈ Icc 0 T, HasDerivAt (fun x => F x s)
      (-(a s)^2 - EAS.originConvolution σ (ρ s) * a s +
        σ * EAS.OriginAssembly.coordinateFlux σ (ρ s) (u s) 0) 0)
    (hVelocity : ∀ s ∈ Icc 0 T, ∀ᶠ x in 𝓝 (0 : ℝ),
      EAS.OriginAssembly.axisVelocity u s x - EAS.OriginAssembly.axisVelocity u 0 x =
        ∫ z in (0 : ℝ)..s, F x z)
    (hρpos : ∀ s ∈ Icc 0 T, ∀ᵐ y ∂volume, 0 ≤ ρ s y)
    (hout : ∀ s ∈ Ioo 0 T, ∀ j : Fin d, ∀ᵐ y ∂volume, 0 ≤ y j.succ * (u s y) j.succ)
    (hzero : a 0 + EAS.originConvolution σ (ρ 0) < 0) :
    T < 1 / (-(a 0 + EAS.originConvolution σ (ρ 0))) ∧
      0 < 1 + T * (a 0 + EAS.originConvolution σ (ρ 0)) ∧
      a T ≤ a T + EAS.originConvolution σ (ρ T) ∧
      a T + EAS.originConvolution σ (ρ T) ≤
        (a 0 + EAS.originConvolution σ (ρ 0)) / (1 + T * (a 0 + EAS.originConvolution σ (ρ 0))) := by
  have hc (j : Fin (d + 1)) := EAS.OriginDensityClassical.coordinate_continuousOn
    ρ u Du bounds hσ.le hdim hDu hρc hDuc hL1 j
  have hb := (EAS.OriginDensityClassical.regular hT hσ hdim ρ u Du bounds
    hDu hρc hDuc hL1 hweak).1
  have hsource : ContinuousOn (fun s => -(a s)^2 - EAS.originConvolution σ (ρ s) * a s +
      σ * EAS.OriginAssembly.coordinateFlux σ (ρ s) (u s) 0) (Icc 0 T) :=
    ((ha.pow 2).neg.sub (hb.mul ha)).add (continuousOn_const.mul (hc 0))
  have hflux : ContinuousOn (fun s => -σ * ∑ j : Fin (d + 1),
      EAS.OriginAssembly.coordinateFlux σ (ρ s) (u s) j) (Icc 0 T) :=
    continuousOn_const.mul (continuousOn_finsetSum Finset.univ (fun j _ => hc j))
  exact EAS.OriginAssembly.compression_from_integrated_equations hT hσ.le hr
    (fun s => ρ s) u a F hV hsource hF hLip hD hVelocity hρpos hout hzero hflux
    (EAS.OriginDensityEvolution.integrated_on hσ hdim bounds hweak)

end EAS.OriginPDEAssembly

#print axioms EAS.OriginPDEAssembly.compression
