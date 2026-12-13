import EAS.ClassicalComponentBounds
import EAS.ClassicalVelocityDifferenceIntegral

namespace EAS.ClassicalForceDifferenceBound

open MeasureTheory Set
open scoped NNReal Topology BoundedContinuousFunction

theorem kernelMass_nonneg (d : ℕ) (σ : ℝ) :
    0 ≤ EAS.SingularConvolution.unitKernelMass d σ := integral_nonneg (fun _ => by positivity)

/-- The actual singular force difference is bounded by the density L1
and uniform errors and the velocity uniform error. -/
theorem component_bound {d : ℕ} {T σ : ℝ} {hT : 0 ≤ T}
    (sol₁ sol₀ : EAS.ClassicalInterval.Solution d T hT σ)
    (hσ : 0 ≤ σ) (hdim : σ < (d : ℝ) + 1) (k : Fin (d + 1)) (s : ℝ) (x : OriginSpace d) :
    |EAS.AlignmentIntegrability.alignment σ (EAS.ClassicalDensityCharacteristics.density sol₁ s)
        (EAS.AlignmentTime.component k (EAS.ClassicalDensityCharacteristics.velocity sol₁ s)) x -
      EAS.AlignmentIntegrability.alignment σ (EAS.ClassicalDensityCharacteristics.density sol₀ s)
        (EAS.AlignmentTime.component k (EAS.ClassicalDensityCharacteristics.velocity sol₀ s)) x| ≤
    (2 * ‖EAS.ClassicalDensityCharacteristics.velocity sol₁ s‖) *
      (EAS.ClassicalDifferenceNorms.densitySup sol₁ sol₀ s * EAS.SingularConvolution.unitKernelMass d σ +
        EAS.ClassicalDifferenceNorms.densityL1 sol₁ sol₀ s) +
    (2 * EAS.ClassicalDifferenceNorms.velocitySup sol₁ sol₀ s) *
      (‖EAS.ClassicalDensityCharacteristics.density sol₀ s‖ * EAS.SingularConvolution.unitKernelMass d σ +
        ∫ y, |EAS.ClassicalDensityCharacteristics.density sol₀ s y|) := by
  let ρ₁ := EAS.ClassicalDensityCharacteristics.density sol₁ s
  let ρ₀ := EAS.ClassicalDensityCharacteristics.density sol₀ s
  let u₁ := EAS.ClassicalDensityCharacteristics.velocity sol₁ s
  let u₀ := EAS.ClassicalDensityCharacteristics.velocity sol₀ s
  have hM₁ (y : OriginSpace d) : |ρ₁ y| ≤ ‖ρ₁‖ := ρ₁.norm_coe_le_norm y
  have hM₀ (y : OriginSpace d) : |ρ₀ y| ≤ ‖ρ₀‖ := ρ₀.norm_coe_le_norm y
  have hMD (y : OriginSpace d) : |ρ₁ y - ρ₀ y| ≤ EAS.ClassicalDifferenceNorms.densitySup sol₁ sol₀ s :=
    (ρ₁ - ρ₀).norm_coe_le_norm y
  have h := EAS.AlignmentContinuity.sub_bound (EAS.AlignmentTime.component k u₁)
    (EAS.AlignmentTime.component k u₀) hσ hdim
    ((EAS.ClassicalDensitySourceL1.density sol₁).integrable s)
    ((EAS.ClassicalDensitySourceL1.density sol₀).integrable s) hM₁ hM₀ _ hMD x
  have hv := EAS.ClassicalComponentBounds.component_norm_le u₁ k
  have hδv := EAS.ClassicalComponentBounds.component_sub_norm_le u₁ u₀ k
  have hQ := kernelMass_nonneg d σ
  obtain ⟨hρe, hρs, hue, hDue⟩ := EAS.ClassicalDifferenceNorms.nonneg sol₁ sol₀ s
  apply h.trans
  change (2 * ‖EAS.AlignmentTime.component k u₁‖) *
      (EAS.ClassicalDifferenceNorms.densitySup sol₁ sol₀ s * EAS.SingularConvolution.unitKernelMass d σ +
        EAS.ClassicalDifferenceNorms.densityL1 sol₁ sol₀ s) +
    (2 * ‖EAS.AlignmentTime.component k u₁ - EAS.AlignmentTime.component k u₀‖) *
      (‖ρ₀‖ * EAS.SingularConvolution.unitKernelMass d σ + ∫ y, |ρ₀ y|) ≤ _
  gcongr <;> first | assumption | positivity

/-- The velocity-difference source is controlled uniformly in space and
component by the total uniqueness error. -/
theorem uniform_source {d : ℕ} {T σ : ℝ} {hT : 0 ≤ T}
    (sol₁ sol₀ : EAS.ClassicalInterval.Solution d T hT σ)
    (hσ : 0 ≤ σ) (hdim : σ < (d : ℝ) + 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Icc 0 T, ∀ k x,
      |EAS.ClassicalVelocityDifferenceIntegral.source sol₁ sol₀ k (s, x)| ≤
        C * EAS.ClassicalDifferenceNorms.total sol₁ sol₀ s := by
  obtain ⟨U, hU⟩ := EAS.CompactClassicalBounds.exists_uniform_norm_bound
    (EAS.ClassicalDensityCharacteristics.velocity sol₁)
    (EAS.ClassicalInterval.extend_continuous hT sol₁.fields.velocity_continuous).continuousOn
  obtain ⟨M, hM⟩ := EAS.CompactClassicalBounds.exists_uniform_norm_bound
    (EAS.ClassicalDensityCharacteristics.density sol₀)
    (EAS.ClassicalInterval.extend_continuous hT sol₀.fields.density_continuous).continuousOn
  obtain ⟨K, hK⟩ := EAS.CompactClassicalBounds.exists_uniform_norm_bound
    (EAS.ClassicalInterval.extend hT sol₀.fields.velocityDeriv)
    (EAS.ClassicalInterval.extend_continuous hT sol₀.fields.velocityDeriv_continuous).continuousOn
  have hmass := (EAS.ClassicalDensitySourceL1.density sol₀).continuous_mass
  simp only [Real.norm_eq_abs] at hmass
  obtain ⟨N, hN⟩ := EAS.CompactClassicalBounds.exists_uniform_norm_bound
    (fun s => ∫ y, |EAS.ClassicalDensityCharacteristics.density sol₀ s y|) hmass.continuousOn
  let Q := EAS.SingularConvolution.unitKernelMass d σ
  let C : ℝ := 2 * (U : ℝ) * (Q + 1) + 2 * ((M : ℝ) * Q + (N : ℝ)) + (K : ℝ)
  have hQ : 0 ≤ Q := kernelMass_nonneg d σ
  refine ⟨C, by positivity, ?_⟩
  intro s hs k x
  have hu := hU s hs
  have hm := hM s hs
  have hn : (∫ y, |EAS.ClassicalDensityCharacteristics.density sol₀ s y|) ≤ (N : ℝ) :=
    (le_abs_self _).trans (hN s hs)
  have hk := ((EAS.ClassicalInterval.extend hT sol₀.fields.velocityDeriv s).norm_coe_le_norm x).trans (hK s hs)
  have hδ : ‖EAS.ClassicalDensityCharacteristics.velocity sol₁ s x -
      EAS.ClassicalDensityCharacteristics.velocity sol₀ s x‖ ≤ EAS.ClassicalDifferenceNorms.velocitySup sol₁ sol₀ s :=
    (EAS.ClassicalDensityCharacteristics.velocity sol₁ s - EAS.ClassicalDensityCharacteristics.velocity sol₀ s).norm_coe_le_norm x
  have hadv : |(EAS.ClassicalInterval.extend hT sol₀.fields.velocityDeriv s x
      (EAS.ClassicalDensityCharacteristics.velocity sol₁ s x - EAS.ClassicalDensityCharacteristics.velocity sol₀ s x)) k| ≤
      (K : ℝ) * EAS.ClassicalDifferenceNorms.velocitySup sol₁ sol₀ s := by
    have h := (PiLp.norm_apply_le _ k).trans
      ((EAS.ClassicalInterval.extend hT sol₀.fields.velocityDeriv s x).le_opNorm
        (EAS.ClassicalDensityCharacteristics.velocity sol₁ s x - EAS.ClassicalDensityCharacteristics.velocity sol₀ s x))
    exact h.trans (mul_le_mul hk hδ (norm_nonneg _) K.coe_nonneg)
  obtain ⟨hρe, hρs, hue, hDue⟩ := EAS.ClassicalDifferenceNorms.nonneg sol₁ sol₀ s
  obtain ⟨hle₁, hle₂, hle₃, _⟩ := EAS.ClassicalDifferenceNorms.components_le_total sol₁ sol₀ s
  have hEn : 0 ≤ EAS.ClassicalDifferenceNorms.total sol₁ sol₀ s := hue.trans hle₃
  have hforce := component_bound sol₁ sol₀ hσ hdim k s x
  have hsource : |EAS.ClassicalVelocityDifferenceIntegral.source sol₁ sol₀ k (s, x)| ≤
      (2 * ‖EAS.ClassicalDensityCharacteristics.velocity sol₁ s‖) *
        (EAS.ClassicalDifferenceNorms.densitySup sol₁ sol₀ s * Q + EAS.ClassicalDifferenceNorms.densityL1 sol₁ sol₀ s) +
      (2 * EAS.ClassicalDifferenceNorms.velocitySup sol₁ sol₀ s) *
        (‖EAS.ClassicalDensityCharacteristics.density sol₀ s‖ * Q + ∫ y, |EAS.ClassicalDensityCharacteristics.density sol₀ s y|) +
      (K : ℝ) * EAS.ClassicalDifferenceNorms.velocitySup sol₁ sol₀ s :=
    (abs_sub _ _).trans (add_le_add hforce hadv)
  apply hsource.trans
  calc
    _ ≤ (2 * (U : ℝ)) * (EAS.ClassicalDifferenceNorms.total sol₁ sol₀ s * Q + EAS.ClassicalDifferenceNorms.total sol₁ sol₀ s) +
        (2 * EAS.ClassicalDifferenceNorms.total sol₁ sol₀ s) * ((M : ℝ) * Q + (N : ℝ)) +
        (K : ℝ) * EAS.ClassicalDifferenceNorms.total sol₁ sol₀ s := by
      gcongr <;> first | assumption | positivity
    _ = _ := by dsimp only [C]; ring

end EAS.ClassicalForceDifferenceBound

#print axioms EAS.ClassicalForceDifferenceBound.uniform_source
