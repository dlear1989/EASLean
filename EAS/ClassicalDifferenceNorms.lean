import EAS.ClassicalDensitySourceL1

namespace EAS.ClassicalDifferenceNorms

open MeasureTheory
open scoped Topology BoundedContinuousFunction

variable {d : ℕ} {T σ : ℝ} {hT : 0 ≤ T}

noncomputable def densityL1 (sol₁ sol₀ : EAS.ClassicalInterval.Solution d T hT σ) (s : ℝ) : ℝ :=
  ∫ x, |EAS.ClassicalDensityCharacteristics.density sol₁ s x - EAS.ClassicalDensityCharacteristics.density sol₀ s x|

noncomputable def densitySup (sol₁ sol₀ : EAS.ClassicalInterval.Solution d T hT σ) (s : ℝ) : ℝ :=
  ‖EAS.ClassicalDensityCharacteristics.density sol₁ s - EAS.ClassicalDensityCharacteristics.density sol₀ s‖

noncomputable def velocitySup (sol₁ sol₀ : EAS.ClassicalInterval.Solution d T hT σ) (s : ℝ) : ℝ :=
  ‖EAS.ClassicalDensityCharacteristics.velocity sol₁ s - EAS.ClassicalDensityCharacteristics.velocity sol₀ s‖

noncomputable def derivativeSup (sol₁ sol₀ : EAS.ClassicalInterval.Solution d T hT σ) (s : ℝ) : ℝ :=
  dist (EAS.ClassicalInterval.extend hT sol₁.fields.velocityDeriv s)
    (EAS.ClassicalInterval.extend hT sol₀.fields.velocityDeriv s)

noncomputable def total (sol₁ sol₀ : EAS.ClassicalInterval.Solution d T hT σ) (s : ℝ) : ℝ :=
  densityL1 sol₁ sol₀ s + densitySup sol₁ sol₀ s + velocitySup sol₁ sol₀ s + derivativeSup sol₁ sol₀ s

theorem nonneg (sol₁ sol₀ : EAS.ClassicalInterval.Solution d T hT σ) (s : ℝ) :
    0 ≤ densityL1 sol₁ sol₀ s ∧ 0 ≤ densitySup sol₁ sol₀ s ∧
    0 ≤ velocitySup sol₁ sol₀ s ∧ 0 ≤ derivativeSup sol₁ sol₀ s :=
  ⟨integral_nonneg (fun _ => abs_nonneg _), norm_nonneg _, norm_nonneg _, dist_nonneg⟩

theorem components_le_total (sol₁ sol₀ : EAS.ClassicalInterval.Solution d T hT σ) (s : ℝ) :
    densityL1 sol₁ sol₀ s ≤ total sol₁ sol₀ s ∧ densitySup sol₁ sol₀ s ≤ total sol₁ sol₀ s ∧
    velocitySup sol₁ sol₀ s ≤ total sol₁ sol₀ s ∧ derivativeSup sol₁ sol₀ s ≤ total sol₁ sol₀ s := by
  obtain ⟨ha, hb, hc, hd⟩ := nonneg sol₁ sol₀ s
  unfold total
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

theorem continuous_total (sol₁ sol₀ : EAS.ClassicalInterval.Solution d T hT σ) :
    Continuous (total sol₁ sol₀) := by
  have hmass := ((EAS.ClassicalDensitySourceL1.density sol₁).sub
    (EAS.ClassicalDensitySourceL1.density sol₀)).continuous_mass
  simp only [Real.norm_eq_abs] at hmass
  have hr₁ := EAS.ClassicalInterval.extend_continuous hT sol₁.fields.density_continuous
  have hr₀ := EAS.ClassicalInterval.extend_continuous hT sol₀.fields.density_continuous
  have hu₁ := EAS.ClassicalInterval.extend_continuous hT sol₁.fields.velocity_continuous
  have hu₀ := EAS.ClassicalInterval.extend_continuous hT sol₀.fields.velocity_continuous
  have hd₁ := EAS.ClassicalInterval.extend_continuous hT sol₁.fields.velocityDeriv_continuous
  have hd₀ := EAS.ClassicalInterval.extend_continuous hT sol₀.fields.velocityDeriv_continuous
  exact ((hmass.add (hr₁.sub hr₀).norm).add (hu₁.sub hu₀).norm).add (hd₁.dist hd₀)

end EAS.ClassicalDifferenceNorms

#print axioms EAS.ClassicalDifferenceNorms.continuous_total
