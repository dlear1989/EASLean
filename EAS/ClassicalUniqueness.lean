import EAS.ClassicalDensityL1Estimate
import EAS.ClassicalDensitySupEstimate
import EAS.ClassicalVelocitySupEstimate
import EAS.ClassicalVelocityDerivativeEstimate
import EAS.ClassicalParity

namespace EAS.ClassicalUniqueness

open MeasureTheory Set
open scoped NNReal Topology BoundedContinuousFunction

/-- Uniqueness in the manuscript's classical class. All four estimates
are derived from the genuine PDEs; none is supplied as a hypothesis. -/
theorem equal {d : ℕ} {T σ : ℝ} {hT : 0 ≤ T}
    (sol₁ sol₀ : EAS.ClassicalInterval.Solution d T hT σ)
    (hσ : 0 ≤ σ) (hdim : σ < (d : ℝ) + 1)
    (hr₀ : EAS.ClassicalDensityW11.Regular sol₀.fields)
    (hρinit : ∀ x, sol₁.fields.density ⟨0, le_rfl, hT⟩ x = sol₀.fields.density ⟨0, le_rfl, hT⟩ x)
    (huinit : ∀ x, sol₁.fields.velocity ⟨0, le_rfl, hT⟩ x = sol₀.fields.velocity ⟨0, le_rfl, hT⟩ x) :
    ∀ t x, sol₁.fields.density t x = sol₀.fields.density t x ∧
      sol₁.fields.velocity t x = sol₀.fields.velocity t x := by
  obtain ⟨C₁, hC₁, h₁⟩ := EAS.ClassicalDensityL1Estimate.estimate sol₁ sol₀ hr₀ hρinit
  obtain ⟨C₂, hC₂, h₂⟩ := EAS.ClassicalDensitySupEstimate.estimate sol₁ sol₀ hρinit
  obtain ⟨C₃, hC₃, h₃⟩ := EAS.ClassicalVelocitySupEstimate.estimate sol₁ sol₀ hσ hdim huinit
  obtain ⟨C₄, hC₄, h₄⟩ := EAS.ClassicalVelocityDerivativeEstimate.estimate sol₁ sol₀ hσ hdim huinit
  let E := EAS.ClassicalDifferenceNorms.total sol₁ sol₀
  let C := C₁ + C₂ + C₃ + C₄
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hc : ContinuousOn E (Icc 0 T) := (EAS.ClassicalDifferenceNorms.continuous_total sol₁ sol₀).continuousOn
  have hestimate (t : ℝ) (ht : t ∈ Icc 0 T) : E t ≤ C * ∫ s in (0 : ℝ)..t, E s := by
    have h := add_le_add (add_le_add (add_le_add (h₁ t ht) (h₂ t ht)) (h₃ t ht)) (h₄ t ht)
    change E t ≤ _ at h
    exact h.trans_eq (by dsimp only [C]; ring)
  have hzero (t : ℝ) (ht : t ∈ Icc 0 T) : E t = 0 := by
    have h := EAS.continuation_integral (T := T) (A := 0) (a := fun _ => C) (y := E)
      continuousOn_const hc (fun _ _ => hC) (by
        intro r hr
        simpa only [zero_add, intervalIntegral.integral_const_mul] using hestimate r hr) ht
    have hn : 0 ≤ E t := (EAS.ClassicalDifferenceNorms.nonneg sol₁ sol₀ t).1.trans
      (EAS.ClassicalDifferenceNorms.components_le_total sol₁ sol₀ t).1
    exact le_antisymm (by simpa only [zero_mul] using h) hn
  intro t x
  have hz := hzero t.val t.property
  obtain ⟨_, hρ, hu, _⟩ := EAS.ClassicalDifferenceNorms.components_le_total sol₁ sol₀ t.val
  have hρn : EAS.ClassicalDifferenceNorms.densitySup sol₁ sol₀ t.val = 0 := by
    exact le_antisymm (hρ.trans_eq hz) (EAS.ClassicalDifferenceNorms.nonneg sol₁ sol₀ t.val).2.1
  have hun : EAS.ClassicalDifferenceNorms.velocitySup sol₁ sol₀ t.val = 0 := by
    exact le_antisymm (hu.trans_eq hz) (EAS.ClassicalDifferenceNorms.nonneg sol₁ sol₀ t.val).2.2.1
  have hρeq : EAS.ClassicalDensityCharacteristics.density sol₁ t.val =
      EAS.ClassicalDensityCharacteristics.density sol₀ t.val := sub_eq_zero.mp (norm_eq_zero.mp hρn)
  have hueq : EAS.ClassicalDensityCharacteristics.velocity sol₁ t.val =
      EAS.ClassicalDensityCharacteristics.velocity sol₀ t.val := sub_eq_zero.mp (norm_eq_zero.mp hun)
  constructor
  · simpa only [EAS.ClassicalDensityCharacteristics.density,
      EAS.ClassicalInterval.extend_of_mem hT _ t.property] using
        congrArg (fun f : OriginSpace d →ᵇ ℝ => f x) hρeq
  · simpa only [EAS.ClassicalDensityCharacteristics.velocity,
      EAS.ClassicalInterval.extend_of_mem hT _ t.property] using
        congrArg (fun f : OriginSpace d →ᵇ OriginSpace d => f x) hueq

/-- The uniqueness input previously left explicit in the parity theorem
is now a consequence of the actual classical equations and W11 class. -/
theorem unique {d : ℕ} {T σ : ℝ} {hT : 0 ≤ T}
    (sol : EAS.ClassicalInterval.Solution d T hT σ)
    (hr : EAS.ClassicalDensityW11.Regular sol.fields)
    (hσ : 0 ≤ σ) (hdim : σ < (d : ℝ) + 1) : EAS.ClassicalParity.Unique sol := by
  intro other _ hρ hu
  exact equal other sol hσ hdim hr hρ hu

end EAS.ClassicalUniqueness

#print axioms EAS.ClassicalUniqueness.equal
#print axioms EAS.ClassicalUniqueness.unique
