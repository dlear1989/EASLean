import EAS.AlignmentDifferenceLipschitz

namespace EAS.ClassicalForceDifferenceLipschitz

open MeasureTheory Set
open scoped NNReal BoundedContinuousFunction

/-- The actual singular force difference is Lipschitz in space, with
smallness measured by density L1/Linf and the velocity derivative error. -/
theorem bound {d : ℕ} {T σ : ℝ} {hT : 0 ≤ T}
    (sol₁ sol₀ : EAS.ClassicalInterval.Solution d T hT σ)
    (hσ : 0 ≤ σ) (hdim : σ < (d : ℝ) + 1) (k : Fin (d + 1)) (s : ℝ) :
    LipschitzWith (((d + 1 : ℕ) : ℝ≥0) * Real.toNNReal
      ((σ + 1) * ‖EAS.ClassicalInterval.extend hT sol₁.fields.velocityDeriv s‖ *
        (EAS.ClassicalDifferenceNorms.densitySup sol₁ sol₀ s * EAS.SingularConvolution.unitKernelMass d σ +
          EAS.ClassicalDifferenceNorms.densityL1 sol₁ sol₀ s) +
      (σ + 1) * EAS.ClassicalDifferenceNorms.derivativeSup sol₁ sol₀ s *
        (‖EAS.ClassicalDensityCharacteristics.density sol₀ s‖ * EAS.SingularConvolution.unitKernelMass d σ +
          ∫ y, |EAS.ClassicalDensityCharacteristics.density sol₀ s y|)))
      (fun x => EAS.AlignmentIntegrability.alignment σ (EAS.ClassicalDensityCharacteristics.density sol₁ s)
          (EAS.AlignmentTime.component k (EAS.ClassicalDensityCharacteristics.velocity sol₁ s)) x -
        EAS.AlignmentIntegrability.alignment σ (EAS.ClassicalDensityCharacteristics.density sol₀ s)
          (EAS.AlignmentTime.component k (EAS.ClassicalDensityCharacteristics.velocity sol₀ s)) x) := by
  let ρ₁ := EAS.ClassicalDensityCharacteristics.density sol₁ s
  let ρ₀ := EAS.ClassicalDensityCharacteristics.density sol₀ s
  let u₁ := EAS.ClassicalDensityCharacteristics.velocity sol₁ s
  let u₀ := EAS.ClassicalDensityCharacteristics.velocity sol₀ s
  let Du₁ := EAS.ClassicalInterval.extend hT sol₁.fields.velocityDeriv s
  let Du₀ := EAS.ClassicalInterval.extend hT sol₀.fields.velocityDeriv s
  let K₁ := Real.toNNReal ‖Du₁‖
  let K₀ := Real.toNNReal ‖Du₀‖
  let KD := Real.toNNReal (EAS.ClassicalDifferenceNorms.derivativeSup sol₁ sol₀ s)
  have hN₁ : 0 ≤ ‖Du₁‖ := by rw [BoundedContinuousFunction.norm_def]; exact dist_nonneg
  have hN₀ : 0 ≤ ‖Du₀‖ := by rw [BoundedContinuousFunction.norm_def]; exact dist_nonneg
  have hK₁ : (K₁ : ℝ) = ‖Du₁‖ := Real.coe_toNNReal _ hN₁
  have hK₀ : (K₀ : ℝ) = ‖Du₀‖ := Real.coe_toNNReal _ hN₀
  have hKD : (KD : ℝ) = EAS.ClassicalDifferenceNorms.derivativeSup sol₁ sol₀ s :=
    Real.coe_toNNReal _ (EAS.ClassicalDifferenceNorms.nonneg sol₁ sol₀ s).2.2.2
  have hu₁ : LipschitzWith K₁ u₁ := EAS.ClassicalSpatialBounds.lipschitz_of_derivative_bound
    u₁ (fun x => Du₁ x) (sol₁.fields.velocity_hasFDerivAt (projIcc 0 T hT s))
    (fun x => by rw [hK₁]; exact Du₁.norm_coe_le_norm x)
  have hu₀ : LipschitzWith K₀ u₀ := EAS.ClassicalSpatialBounds.lipschitz_of_derivative_bound
    u₀ (fun x => Du₀ x) (sol₀.fields.velocity_hasFDerivAt (projIcc 0 T hT s))
    (fun x => by rw [hK₀]; exact Du₀.norm_coe_le_norm x)
  have hv₁ := EAS.ClassicalComponentBounds.component_lipschitz _ hu₁ k
  have hv₀ := EAS.ClassicalComponentBounds.component_lipschitz _ hu₀ k
  have hvD : LipschitzWith KD (fun x => (u₁ x) k - (u₀ x) k) := by
    simpa only [PiLp.sub_apply] using EAS.ClassicalComponentBounds.component_lipschitz _
      (EAS.ClassicalComponentBounds.difference_lipschitz sol₁ sol₀ s) k
  let dv₁ : Fin (d + 1) → OriginSpace d → ℝ := fun i x => (Du₁ x (EuclideanSpace.single i 1)) k
  let dv₀ : Fin (d + 1) → OriginSpace d → ℝ := fun i x => (Du₀ x (EuclideanSpace.single i 1)) k
  have hD₁ (i : Fin (d + 1)) (x : OriginSpace d) : |dv₁ i x| ≤ (K₁ : ℝ) := by
    rw [hK₁]
    exact (EAS.ClassicalSpatialBounds.derivative_component_bound (Du₁ x) i k).trans (Du₁.norm_coe_le_norm x)
  have hDD (i : Fin (d + 1)) (x : OriginSpace d) : |dv₁ i x - dv₀ i x| ≤ (KD : ℝ) := by
    have hb : ‖Du₁ x - Du₀ x‖ ≤ EAS.ClassicalDifferenceNorms.derivativeSup sol₁ sol₀ s := by
      rw [← dist_eq_norm]
      exact BoundedContinuousFunction.dist_coe_le_dist (f := Du₁) (g := Du₀) x
    rw [hKD]
    simpa only [ContinuousLinearMap.sub_apply, PiLp.sub_apply, dv₁, dv₀] using
      (EAS.ClassicalSpatialBounds.derivative_component_bound (Du₁ x - Du₀ x) i k).trans hb
  have h := EAS.AlignmentDifferenceLipschitz.bound (fun x => ρ₁ x) (fun x => ρ₀ x)
    (fun x => (u₁ x) k) (fun x => (u₀ x) k) dv₁ dv₀ hσ hdim
    ((EAS.ClassicalDensitySourceL1.density sol₁).integrable s)
    ((EAS.ClassicalDensitySourceL1.density sol₀).integrable s)
    (fun x => ρ₁.norm_coe_le_norm x) (fun x => ρ₀.norm_coe_le_norm x)
    (fun x => (ρ₁ - ρ₀).norm_coe_le_norm x) hv₁ hv₀ hvD
    (fun x => (PiLp.norm_apply_le (u₁ x) k).trans (u₁.norm_coe_le_norm x))
    (fun x => (PiLp.norm_apply_le (u₀ x) k).trans (u₀.norm_coe_le_norm x))
    (fun i x r => EAS.ClassicalComponentBounds.axis_derivative u₁ (fun x => Du₁ x)
      (sol₁.fields.velocity_hasFDerivAt (projIcc 0 T hT s)) i k x r)
    (fun i x r => EAS.ClassicalComponentBounds.axis_derivative u₀ (fun x => Du₀ x)
      (sol₀.fields.velocity_hasFDerivAt (projIcc 0 T hT s)) i k x r) hD₁ hDD
  simpa only [hK₁, hKD, ρ₁, ρ₀, u₁, u₀, Du₁, EAS.ClassicalDifferenceNorms.densityL1,
    EAS.ClassicalDifferenceNorms.densitySup, EAS.AlignmentIntegrability.alignment, EAS.AlignmentTime.component_apply] using h

end EAS.ClassicalForceDifferenceLipschitz

#print axioms EAS.ClassicalForceDifferenceLipschitz.bound
