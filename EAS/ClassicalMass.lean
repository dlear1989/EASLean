import EAS.WeakMassConservation
import EAS.ClassicalDensitySourceL1
import EAS.ClassicalContinuity
import EAS.CompactClassicalBounds

namespace EAS.ClassicalMass

open MeasureTheory Set
open scoped NNReal Topology BoundedContinuousFunction

/-- Total mass is conserved by the actual classical continuity equation.
The proof uses compact cutoffs and requires no flow Jacobian, positivity
or finite moment of the density. -/
theorem conserved {d : ℕ} {T σ : ℝ} {hT : 0 ≤ T}
    (sol : EAS.ClassicalInterval.Solution d T hT σ) :
    ∀ t ∈ Icc 0 T, (∫ x, EAS.ClassicalDensityCharacteristics.density sol t x) =
      ∫ x, EAS.ClassicalDensityCharacteristics.density sol 0 x := by
  let ρ := EAS.ClassicalDensityCharacteristics.density sol
  let Dρ := EAS.ClassicalInterval.extend hT sol.fields.densityDeriv
  let u := EAS.ClassicalDensityCharacteristics.velocity sol
  let Du := EAS.ClassicalInterval.extend hT sol.fields.velocityDeriv
  have hr := EAS.ClassicalInterval.extend_continuous hT sol.fields.density_continuous
  have hDr := EAS.ClassicalInterval.extend_continuous hT sol.fields.densityDeriv_continuous
  have hu := EAS.ClassicalInterval.extend_continuous hT sol.fields.velocity_continuous
  have hDu := EAS.ClassicalInterval.extend_continuous hT sol.fields.velocityDeriv_continuous
  have hw := EAS.ClassicalContinuity.tested_on hT ρ Dρ u Du hr.continuousOn hDr.continuousOn hu.continuousOn hDu.continuousOn
    (fun s _ => sol.fields.density_hasFDerivAt (projIcc 0 T hT s))
    (fun s _ => sol.fields.velocity_hasFDerivAt (projIcc 0 T hT s)) sol.density_equation
  obtain ⟨U, hU⟩ := EAS.CompactClassicalBounds.exists_uniform_norm_bound u hu.continuousOn
  have hm := (EAS.ClassicalDensitySourceL1.density sol).continuous_mass
  simp only [Real.norm_eq_abs] at hm
  obtain ⟨N, hN⟩ := EAS.CompactClassicalBounds.exists_uniform_norm_bound (fun s => ∫ x, |ρ s x|) hm.continuousOn
  intro t ht
  exact EAS.WeakMassConservation.mass (fun s => ρ s) (fun s => u s) ht.1
    (fun s _ => (EAS.ClassicalDensitySourceL1.density sol).integrable s)
    (fun s hs x => ((u s).norm_coe_le_norm x).trans (hU s ⟨hs.1, hs.2.trans ht.2⟩))
    (fun s hs => (le_abs_self _).trans (hN s ⟨hs.1, hs.2.trans ht.2⟩)) (hw t ht)

end EAS.ClassicalMass

#print axioms EAS.ClassicalMass.conserved
