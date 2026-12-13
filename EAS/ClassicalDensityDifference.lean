import EAS.ClassicalDensityCharacteristics

namespace EAS.ClassicalDensityDifference

open MeasureTheory Set
open scoped NNReal Topology BoundedContinuousFunction

/-- The density PDE along an arbitrary differentiable curve. This also
allows comparing two solutions along the characteristics of the first. -/
theorem derivative_on_curve {d : ℕ} {T σ : ℝ} {hT : 0 ≤ T}
    (sol : EAS.ClassicalInterval.Solution d T hT σ)
    (γ : ℝ → OriginSpace d) (v : OriginSpace d) {s : ℝ}
    (hs : s ∈ Ioo 0 T) (hγ : HasDerivAt γ v s) :
    HasDerivAt (fun r => EAS.ClassicalDensityCharacteristics.density sol r (γ r))
      (EAS.ClassicalInterval.extend hT sol.fields.densityDeriv s (γ s)
          (v - EAS.ClassicalDensityCharacteristics.velocity sol s (γ s)) -
        EAS.ClassicalDensityCharacteristics.density sol s (γ s) *
          EAS.ClassicalDensityCharacteristics.divergence sol s (γ s)) s := by
  let ρ := EAS.ClassicalDensityCharacteristics.density sol
  let Dρ := EAS.ClassicalInterval.extend hT sol.fields.densityDeriv
  let u := EAS.ClassicalDensityCharacteristics.velocity sol
  let Du := EAS.ClassicalInterval.extend hT sol.fields.velocityDeriv
  let q := EAS.ClassicalDensitySource.source ρ Dρ u Du
  let D : ℝ × OriginSpace d → (OriginSpace d →L[ℝ] ℝ) := fun p => Dρ p.1 p.2
  have hρc := EAS.ClassicalInterval.extend_continuous hT sol.fields.density_continuous
  have hDρc := EAS.ClassicalInterval.extend_continuous hT sol.fields.densityDeriv_continuous
  have huc := EAS.ClassicalInterval.extend_continuous hT sol.fields.velocity_continuous
  have hDuc := EAS.ClassicalInterval.extend_continuous hT sol.fields.velocityDeriv_continuous
  have hsub : ((Ioo (0 : ℝ) T) ×ˢ (univ : Set (OriginSpace d))) ⊆
      ((Icc 0 T) ×ˢ (univ : Set (OriginSpace d))) :=
    fun p hp => ⟨⟨hp.1.1.le, hp.1.2.le⟩, hp.2⟩
  have hqc := (EAS.ClassicalDensitySource.continuousOn_source ρ Dρ u Du
    hρc.continuousOn hDρc.continuousOn huc.continuousOn hDuc.continuousOn).mono hsub
  have hDc := (EAS.ClassicalDensitySource.eval_continuousOn Dρ hDρc.continuousOn).mono hsub
  have h := EAS.ClassicalTrajectoryChain.derivative_on_curve
    (fun r => ρ r) q D sol.density_equation
    (fun r _ => sol.fields.density_hasFDerivAt (projIcc 0 T hT r)) hqc hDc γ v hs hγ
  convert h using 1
  dsimp only [q, D, EAS.ClassicalDensitySource.source, EAS.ClassicalDensityCharacteristics.divergence,
    ρ, u, EAS.ClassicalDensityCharacteristics.density, EAS.ClassicalDensityCharacteristics.velocity, Du, Dρ]
  rw [map_sub]
  ring

/-- The nonconservative density-difference equation from the manuscript,
derived on a genuine characteristic of the first classical solution. -/
theorem along_characteristic {d : ℕ} {T σ : ℝ} {hT : 0 ≤ T}
    (sol₁ sol₀ : EAS.ClassicalInterval.Solution d T hT σ)
    (γ : ℝ → OriginSpace d) {s : ℝ} (hs : s ∈ Ioo 0 T)
    (hγ : HasDerivAt γ (EAS.ClassicalDensityCharacteristics.velocity sol₁ s (γ s)) s) :
    HasDerivAt (fun r => EAS.ClassicalDensityCharacteristics.density sol₁ r (γ r) -
        EAS.ClassicalDensityCharacteristics.density sol₀ r (γ r))
      (-((EAS.ClassicalDensityCharacteristics.density sol₁ s (γ s) -
          EAS.ClassicalDensityCharacteristics.density sol₀ s (γ s)) *
          EAS.ClassicalDensityCharacteristics.divergence sol₁ s (γ s)) -
        EAS.ClassicalInterval.extend hT sol₀.fields.densityDeriv s (γ s)
          (EAS.ClassicalDensityCharacteristics.velocity sol₁ s (γ s) -
            EAS.ClassicalDensityCharacteristics.velocity sol₀ s (γ s)) -
        EAS.ClassicalDensityCharacteristics.density sol₀ s (γ s) *
          (EAS.ClassicalDensityCharacteristics.divergence sol₁ s (γ s) -
            EAS.ClassicalDensityCharacteristics.divergence sol₀ s (γ s))) s := by
  have h₁ := derivative_on_curve sol₁ γ _ hs hγ
  have h₀ := derivative_on_curve sol₀ γ _ hs hγ
  convert h₁.sub h₀ using 1
  simp only [sub_self, map_zero]
  ring

end EAS.ClassicalDensityDifference

#print axioms EAS.ClassicalDensityDifference.along_characteristic
