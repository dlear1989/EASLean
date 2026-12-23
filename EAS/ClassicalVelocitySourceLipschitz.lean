import EAS.ClassicalForceDifferenceLipschitz
import EAS.SpatialOperatorProduct

namespace EAS.ClassicalVelocitySourceLipschitz

set_option maxHeartbeats 1500000

open MeasureTheory Set
open scoped NNReal Topology BoundedContinuousFunction

/-- The spatial Lipschitz norm of the actual velocity-difference source
is controlled by the total uniqueness error. All constants come from
compact classical bounds, including the reference velocity Hessian. -/
theorem uniform_source {d : ℕ} {T σ : ℝ} {hT : 0 ≤ T}
    (sol₁ sol₀ : EAS.ClassicalInterval.Solution d T hT σ)
    (hσ : 0 ≤ σ) (hdim : σ < (d : ℝ) + 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Icc 0 T, ∀ k x y,
      dist (EAS.ClassicalVelocityDifferenceIntegral.source sol₁ sol₀ k (s, x))
        (EAS.ClassicalVelocityDifferenceIntegral.source sol₁ sol₀ k (s, y)) ≤
        C * EAS.ClassicalDifferenceNorms.total sol₁ sol₀ s * dist x y := by
  obtain ⟨K₁, hK₁⟩ := EAS.CompactClassicalBounds.exists_uniform_norm_bound
    (EAS.ClassicalInterval.extend hT sol₁.fields.velocityDeriv)
    (EAS.ClassicalInterval.extend_continuous hT sol₁.fields.velocityDeriv_continuous).continuousOn
  obtain ⟨K₀, hK₀⟩ := EAS.CompactClassicalBounds.exists_uniform_norm_bound
    (EAS.ClassicalInterval.extend hT sol₀.fields.velocityDeriv)
    (EAS.ClassicalInterval.extend_continuous hT sol₀.fields.velocityDeriv_continuous).continuousOn
  obtain ⟨H, hH⟩ := EAS.CompactClassicalBounds.exists_uniform_norm_bound
    (EAS.ClassicalInterval.extend hT sol₀.fields.velocitySecond)
    (EAS.ClassicalInterval.extend_continuous hT sol₀.fields.velocitySecond_continuous).continuousOn
  obtain ⟨M, hM⟩ := EAS.CompactClassicalBounds.exists_uniform_norm_bound
    (EAS.ClassicalDensityCharacteristics.density sol₀)
    (EAS.ClassicalInterval.extend_continuous hT sol₀.fields.density_continuous).continuousOn
  have hmass := (EAS.ClassicalDensitySourceL1.density sol₀).continuous_mass
  simp only [Real.norm_eq_abs] at hmass
  obtain ⟨N, hN⟩ := EAS.CompactClassicalBounds.exists_uniform_norm_bound
    (fun s => ∫ y, |EAS.ClassicalDensityCharacteristics.density sol₀ s y|) hmass.continuousOn
  let Q := EAS.SingularConvolution.unitKernelMass d σ
  let Cf : ℝ := ((d : ℝ) + 1) * (σ + 1) * ((K₁ : ℝ) * (Q + 1) + (M : ℝ) * Q + (N : ℝ))
  let C : ℝ := Cf + (H : ℝ) + (K₀ : ℝ)
  have hQ : 0 ≤ Q := EAS.ClassicalForceDifferenceBound.kernelMass_nonneg d σ
  have hCf : 0 ≤ Cf := by dsimp only [Cf]; positivity
  refine ⟨C, by positivity, ?_⟩
  intro s hs k x y
  let Du₁ := EAS.ClassicalInterval.extend hT sol₁.fields.velocityDeriv s
  let Du₀ := EAS.ClassicalInterval.extend hT sol₀.fields.velocityDeriv s
  let δu := EAS.ClassicalDensityCharacteristics.velocity sol₁ s - EAS.ClassicalDensityCharacteristics.velocity sol₀ s
  let E := EAS.ClassicalDifferenceNorms.total sol₁ sol₀ s
  have hk₁ : ‖Du₁‖ ≤ (K₁ : ℝ) := hK₁ s hs
  have hk₀ : ‖Du₀‖ ≤ (K₀ : ℝ) := hK₀ s hs
  have hm := hM s hs
  have hn : (∫ y, |EAS.ClassicalDensityCharacteristics.density sol₀ s y|) ≤ (N : ℝ) :=
    (le_abs_self _).trans (hN s hs)
  obtain ⟨hρe, hρs, hue, hDue⟩ := EAS.ClassicalDifferenceNorms.nonneg sol₁ sol₀ s
  obtain ⟨hle₁, hle₂, hle₃, hle₄⟩ := EAS.ClassicalDifferenceNorms.components_le_total sol₁ sol₀ s
  have hEn : 0 ≤ E := hue.trans hle₃
  let B : ℝ := (σ + 1) * ‖Du₁‖ *
      (EAS.ClassicalDifferenceNorms.densitySup sol₁ sol₀ s * Q + EAS.ClassicalDifferenceNorms.densityL1 sol₁ sol₀ s) +
    (σ + 1) * EAS.ClassicalDifferenceNorms.derivativeSup sol₁ sol₀ s *
      (‖EAS.ClassicalDensityCharacteristics.density sol₀ s‖ * Q + ∫ y, |EAS.ClassicalDensityCharacteristics.density sol₀ s y|)
  have hDu₁n : 0 ≤ ‖Du₁‖ := by rw [BoundedContinuousFunction.norm_def]; exact dist_nonneg
  have hDu₀n : 0 ≤ ‖Du₀‖ := by rw [BoundedContinuousFunction.norm_def]; exact dist_nonneg
  have hBn : 0 ≤ B := by dsimp only [B]; positivity
  have hB : B ≤ (σ + 1) * ((K₁ : ℝ) * (Q + 1) + (M : ℝ) * Q + (N : ℝ)) * E := by
    calc
      _ ≤ (σ + 1) * (K₁ : ℝ) * (E * Q + E) + (σ + 1) * E * ((M : ℝ) * Q + (N : ℝ)) := by
        dsimp only [B]
        gcongr <;> first | assumption | positivity
      _ = _ := by ring
  let A (z : OriginSpace d) : ℝ :=
    EAS.AlignmentIntegrability.alignment σ (EAS.ClassicalDensityCharacteristics.density sol₁ s)
        (EAS.AlignmentTime.component k (EAS.ClassicalDensityCharacteristics.velocity sol₁ s)) z -
      EAS.AlignmentIntegrability.alignment σ (EAS.ClassicalDensityCharacteristics.density sol₀ s)
        (EAS.AlignmentTime.component k (EAS.ClassicalDensityCharacteristics.velocity sol₀ s)) z
  have hforce : dist (A x) (A y) ≤ Cf * E * dist x y := by
    have h := (EAS.ClassicalForceDifferenceLipschitz.bound sol₁ sol₀ hσ hdim k s).dist_le_mul x y
    have hcard : ((((d + 1 : ℕ) : ℝ≥0)) : ℝ) = (d : ℝ) + 1 := by simp
    change dist (A x) (A y) ≤ ((((d + 1 : ℕ) : ℝ≥0)) : ℝ) * (Real.toNNReal B : ℝ) * dist x y at h
    rw [hcard, Real.coe_toNNReal _ hBn] at h
    calc
      _ ≤ ((d : ℝ) + 1) * B * dist x y := h
      _ ≤ ((d : ℝ) + 1) * ((σ + 1) * ((K₁ : ℝ) * (Q + 1) + (M : ℝ) * Q + (N : ℝ)) * E) * dist x y := by gcongr
      _ = _ := by dsimp only [Cf]; ring
  have hDLip : LipschitzWith H Du₀ := EAS.ClassicalSpatialBounds.lipschitz_of_derivative_bound
    Du₀ (fun z => EAS.ClassicalInterval.extend hT sol₀.fields.velocitySecond s z)
    (sol₀.fields.velocityDeriv_hasFDerivAt (projIcc 0 T hT s))
    (fun z => ((EAS.ClassicalInterval.extend hT sol₀.fields.velocitySecond s).norm_coe_le_norm z).trans (hH s hs))
  have hδLip : LipschitzWith (Real.toNNReal (EAS.ClassicalDifferenceNorms.derivativeSup sol₁ sol₀ s)) δu :=
    EAS.ClassicalComponentBounds.difference_lipschitz sol₁ sol₀ s
  have hp := EAS.ClassicalComponentBounds.component_lipschitz _
    (EAS.SpatialOperatorProduct.lipschitz Du₀ δu hDLip hδLip) k
  have hKD : (Real.toNNReal (EAS.ClassicalDifferenceNorms.derivativeSup sol₁ sol₀ s) : ℝ) =
      EAS.ClassicalDifferenceNorms.derivativeSup sol₁ sol₀ s := Real.coe_toNNReal _ hDue
  have hp' := hp.dist_le_mul x y
  rw [hKD] at hp'
  have hAdvn : 0 ≤ (H : ℝ) * ‖δu‖ + ‖Du₀‖ * EAS.ClassicalDifferenceNorms.derivativeSup sol₁ sol₀ s := by positivity
  rw [Real.coe_toNNReal _ hAdvn] at hp'
  have hAdv : dist ((Du₀ x (δu x)) k) ((Du₀ y (δu y)) k) ≤
      ((H : ℝ) + (K₀ : ℝ)) * E * dist x y := by
    apply hp'.trans
    change ((H : ℝ) * EAS.ClassicalDifferenceNorms.velocitySup sol₁ sol₀ s +
      ‖Du₀‖ * EAS.ClassicalDifferenceNorms.derivativeSup sol₁ sol₀ s) * dist x y ≤ _
    calc
      _ ≤ ((H : ℝ) * E + (K₀ : ℝ) * E) * dist x y := by gcongr <;> assumption
      _ = _ := by ring
  change dist (A x - (Du₀ x (δu x)) k) (A y - (Du₀ y (δu y)) k) ≤ _
  calc
    _ ≤ dist (A x) (A y) + dist ((Du₀ x (δu x)) k) ((Du₀ y (δu y)) k) := dist_sub_sub_le _ _ _ _
    _ ≤ Cf * E * dist x y + ((H : ℝ) + (K₀ : ℝ)) * E * dist x y := add_le_add hforce hAdv
    _ = _ := by dsimp only [C]; ring

end EAS.ClassicalVelocitySourceLipschitz

#print axioms EAS.ClassicalVelocitySourceLipschitz.uniform_source
