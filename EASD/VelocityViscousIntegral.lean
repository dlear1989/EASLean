import EASD.VelocityViscousEnergy

open MeasureTheory SobolevSpace SobolevSpace.GraphSpace EAS.MixedSobolev EAS.DataApproximation
open EAS.HomogeneousInterpolation
open scoped ENNReal Sobolev InnerProductSpace

namespace EAS.HomogeneousEmbedding
noncomputable section

variable {n k : ℕ} [NeZero n] (hk0 : 0 < k) (hk : (n : ℝ) < 2 * k)

/-- Integrated homogeneous estimate, including times when the seminorm
vanishes. G can majorize the force without continuity of the force norm. -/
theorem viscous_velocity_integrated :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (U F : ℝ → VField n k) (G : ℝ → ℝ) (a b ε : ℝ),
      a ≤ b → 0 ≤ ε →
      ContinuousOn (fun s => topWordEnergy (U s)) (Set.Icc a b) →
      (∀ s ∈ Set.Ioo a b, ViscousVelocityRows hk0 hk U (F s) s ε) →
      (∀ s ∈ Set.Ioo a b, topWordEnergy (F s) ≤ G s) →
      IntegrableOn (fun s => C * weakJacobianSize hk (U s) * topWordEnergy (U s) +
        velocityForceFactor n k * G s) (Set.Icc a b) →
      topWordEnergy (U b) ≤ topWordEnergy (U a) +
        ∫ s in a..b, C * weakJacobianSize hk (U s) * topWordEnergy (U s) +
          velocityForceFactor n k * G s := by
  obtain ⟨C,hC,hb⟩ := viscous_velocity_energy hk0 hk
  refine ⟨C,hC,fun U F G a b ε hab hε hc hp hg hi => ?_⟩
  have he (s : ℝ) (hs : s ∈ Set.Ioo a b) := hb U (F s) s ε hε (hp s hs)
  have hn (s : ℝ) : 0 ≤ topWordEnergy (U s) := Real.sqrt_nonneg _
  have hsqrt (s : ℝ) := Real.sqrt_sq (hn s)
  have hfac : 0 ≤ velocityForceFactor n k := by unfold velocityForceFactor; positivity
  have h := energy_sqrt_integrated (E := fun s => topWordEnergy (U s) ^ 2)
    hab (hc.pow 2) (fun _ _ => sq_nonneg _) (fun s hs => (he s hs).1) hi
  rw [hsqrt, hsqrt] at h
  apply h
  intro δ hδ t ht
  have hh := he t ht
  have hh' := sqrt_energy_deriv_le hh.1.hasDerivAt (sq_nonneg _) hδ
    (mul_nonneg hC (weakJacobianSize_nonneg hk (U t)))
    (mul_nonneg hfac (show 0 ≤ topWordEnergy (F t) from Real.sqrt_nonneg _))
    (by rw [hsqrt]; exact hh.2)
  rw [hsqrt] at hh'
  exact hh'.trans (add_le_add_right (mul_le_mul_of_nonneg_left (hg t ht) hfac) _)

end
end EAS.HomogeneousEmbedding
#print axioms EAS.HomogeneousEmbedding.viscous_velocity_integrated
