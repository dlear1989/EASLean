import EAS.ClassicalDifferenceNorms

namespace EAS.ClassicalDensitySourceBound

open MeasureTheory
open scoped NNReal Topology BoundedContinuousFunction

variable {d : ℕ} {T σ : ℝ} {hT : 0 ≤ T}

/-- The actual density-difference source is controlled by the three errors
needed for uniqueness. Only the reference density derivative remains local. -/
theorem pointwise (sol₁ sol₀ : EAS.ClassicalInterval.Solution d T hT σ) (s : ℝ) (x : OriginSpace d) :
    |EAS.ClassicalDensityDifferenceIntegral.source sol₁ sol₀ (s, x)| ≤
      ((d : ℝ) + 1) * ‖EAS.ClassicalInterval.extend hT sol₁.fields.velocityDeriv s‖ *
        |EAS.ClassicalDensityCharacteristics.density sol₁ s x - EAS.ClassicalDensityCharacteristics.density sol₀ s x| +
      ‖EAS.ClassicalInterval.extend hT sol₀.fields.densityDeriv s x‖ * EAS.ClassicalDifferenceNorms.velocitySup sol₁ sol₀ s +
      |EAS.ClassicalDensityCharacteristics.density sol₀ s x| * ((d : ℝ) + 1) *
        EAS.ClassicalDifferenceNorms.derivativeSup sol₁ sol₀ s := by
  let Du₁ := EAS.ClassicalInterval.extend hT sol₁.fields.velocityDeriv s
  let Du₀ := EAS.ClassicalInterval.extend hT sol₀.fields.velocityDeriv s
  let u₁ := EAS.ClassicalDensityCharacteristics.velocity sol₁ s
  let u₀ := EAS.ClassicalDensityCharacteristics.velocity sol₀ s
  have hD₁ : ‖Du₁ x‖ ≤ ‖Du₁‖ := Du₁.norm_coe_le_norm x
  have hu : ‖u₁ x - u₀ x‖ ≤ ‖u₁ - u₀‖ := by
    simpa only [BoundedContinuousFunction.sub_apply] using (u₁ - u₀).norm_coe_le_norm x
  have hD : ‖Du₁ x - Du₀ x‖ ≤ dist Du₁ Du₀ := by
    rw [← dist_eq_norm]
    exact BoundedContinuousFunction.dist_coe_le_dist (f := Du₁) (g := Du₀) x
  have h := EAS.ClassicalTrace.density_source_bound
    (EAS.ClassicalDensityCharacteristics.density sol₁ s x)
    (EAS.ClassicalDensityCharacteristics.density sol₀ s x)
    (EAS.ClassicalInterval.extend hT sol₀.fields.densityDeriv s x)
    (u₁ x) (u₀ x) (Du₁ x) (Du₀ x)
  have hs : |EAS.ClassicalDensityDifferenceIntegral.source sol₁ sol₀ (s, x)| ≤
      ((d : ℝ) + 1) * ‖Du₁ x‖ *
        |EAS.ClassicalDensityCharacteristics.density sol₁ s x - EAS.ClassicalDensityCharacteristics.density sol₀ s x| +
      ‖EAS.ClassicalInterval.extend hT sol₀.fields.densityDeriv s x‖ * ‖u₁ x - u₀ x‖ +
      |EAS.ClassicalDensityCharacteristics.density sol₀ s x| * ((d : ℝ) + 1) * ‖Du₁ x - Du₀ x‖ := by
    simpa only [EAS.ClassicalDensityDifferenceIntegral.source, EAS.ClassicalDensityCharacteristics.divergence,
      EAS.ClassicalTrace.trace, neg_mul, Du₁, Du₀, u₁, u₀] using h
  apply hs.trans
  dsimp only [EAS.ClassicalDifferenceNorms.velocitySup, EAS.ClassicalDifferenceNorms.derivativeSup]
  gcongr <;> assumption

/-- The source's L1 norm is controlled by density L1 and velocity W1inf
errors, with the actual reference L1 density and derivative masses. -/
theorem mass (sol₁ sol₀ : EAS.ClassicalInterval.Solution d T hT σ)
    (hr₀ : EAS.ClassicalDensityW11.Regular sol₀.fields) (s : ℝ) :
    (∫ x, |EAS.ClassicalDensityDifferenceIntegral.source sol₁ sol₀ (s, x)|) ≤
      ((d : ℝ) + 1) * ‖EAS.ClassicalInterval.extend hT sol₁.fields.velocityDeriv s‖ *
        EAS.ClassicalDifferenceNorms.densityL1 sol₁ sol₀ s +
      (∫ x, ‖EAS.ClassicalInterval.extend hT sol₀.fields.densityDeriv s x‖) *
        EAS.ClassicalDifferenceNorms.velocitySup sol₁ sol₀ s +
      ((d : ℝ) + 1) * EAS.ClassicalDifferenceNorms.derivativeSup sol₁ sol₀ s *
        ∫ x, |EAS.ClassicalDensityCharacteristics.density sol₀ s x| := by
  have hρ₁ := (EAS.ClassicalDensitySourceL1.density sol₁).integrable s
  have hρ₀ := (EAS.ClassicalDensitySourceL1.density sol₀).integrable s
  have hDr := (EAS.ClassicalDensitySourceL1.densityDerivative sol₀ hr₀).integrable s
  have hS := (EAS.ClassicalDensitySourceL1.continuous sol₁ sol₀ hr₀).integrable s
  let a := ((d : ℝ) + 1) * ‖EAS.ClassicalInterval.extend hT sol₁.fields.velocityDeriv s‖
  let b := EAS.ClassicalDifferenceNorms.velocitySup sol₁ sol₀ s
  let c := EAS.ClassicalDifferenceNorms.derivativeSup sol₁ sol₀ s
  have hA := (hρ₁.sub hρ₀).abs.const_mul a
  have hB := hDr.norm.mul_const b
  have hC := (hρ₀.abs.mul_const ((d : ℝ) + 1)).mul_const c
  calc
    _ ≤ ∫ x, a * |EAS.ClassicalDensityCharacteristics.density sol₁ s x -
          EAS.ClassicalDensityCharacteristics.density sol₀ s x| +
        ‖EAS.ClassicalInterval.extend hT sol₀.fields.densityDeriv s x‖ * b +
        |EAS.ClassicalDensityCharacteristics.density sol₀ s x| * ((d : ℝ) + 1) * c := by
      apply integral_mono hS.abs ((hA.add hB).add hC)
      exact pointwise sol₁ sol₀ s
    _ = _ := by
      have hsum₁ := integral_add hA hB
      have hsum₂ := integral_add (hA.add hB) hC
      simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply] at hsum₁ hsum₂
      rw [hsum₂, hsum₁, integral_const_mul, integral_mul_const, integral_mul_const, integral_mul_const]
      dsimp only [a, b, c, EAS.ClassicalDifferenceNorms.densityL1]
      ring

end EAS.ClassicalDensitySourceBound

#print axioms EAS.ClassicalDensitySourceBound.mass
