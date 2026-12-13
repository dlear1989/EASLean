import EAS.ClassicalInterval

namespace EAS.ClassicalInterval

open MeasureTheory Set

/-- The properties of a classical solution supplied by the reflection,
sign and density-transport arguments in blocks B and C. -/
structure OriginConditions {d : ℕ} {T : ℝ} (f : Fields d T) : Prop where
  velocity_zero : ∀ t, f.velocity t 0 = 0
  transverse_even : ∀ t, ∀ j : Fin d, ∀ s,
    (f.velocity t (EAS.OriginLongitudinalFields.axis (-s))) j.succ =
      (f.velocity t (EAS.OriginLongitudinalFields.axis s)) j.succ
  density_nonneg : ∀ t, ∀ y, 0 ≤ f.density t y
  transverse_outward : ∀ t, ∀ j : Fin d, ∀ y, 0 ≤ y j.succ * (f.velocity t y) j.succ

noncomputable def initialCompression {d : ℕ} {T : ℝ} (hT : 0 ≤ T) (σ : ℝ) (f : Fields d T) : ℝ :=
  longitudinal f ⟨0, le_rfl, hT⟩ + EAS.originConvolution σ (f.density ⟨0, le_rfl, hT⟩)

/-- The maximal lifespan bound, allowing an initially infinite lifespan.
It is enough to have classical restrictions to every compact time interval,
with the same negative initial compression and the B–C properties. -/
theorem lifespan_le {d : ℕ} {σ g₀ : ℝ} {Tstar : WithTop ℝ}
    (hσ : 0 < σ) (hdim : σ < (d : ℝ) + 1) (hnegative : g₀ < 0)
    (hsol : ∀ t : ℝ, ∀ ht : 0 ≤ t, (t : WithTop ℝ) < Tstar →
      ∃ sol : Solution d t ht σ,
        OriginConditions sol.fields ∧ initialCompression ht σ sol.fields = g₀) :
    Tstar ≤ ((1 / (-g₀) : ℝ) : WithTop ℝ) := by
  apply EAS.MaximalLifespan.lifespan_le_reciprocal hnegative
  intro t ht htT
  obtain ⟨sol, hcond, hinit⟩ := hsol t ht htT
  have hzero : initialCompression ht σ sol.fields < 0 := by rw [hinit]; exact hnegative
  have h := (compression ht hσ hdim sol hcond.velocity_zero hcond.transverse_even
    hcond.density_nonneg hcond.transverse_outward hzero).1
  change t < 1 / (-initialCompression ht σ sol.fields) at h
  rwa [hinit] at h

end EAS.ClassicalInterval

#print axioms EAS.ClassicalInterval.lifespan_le
