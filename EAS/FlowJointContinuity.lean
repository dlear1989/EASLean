import EAS.ClassicalFlowHomeomorph

namespace EAS.FlowJointContinuity

open MeasureTheory Set
open scoped NNReal Topology BoundedContinuousFunction

/-- Uniform bounded speed and uniform spatial Lipschitz dependence give
joint Lipschitz dependence on time and the initial particle. -/
theorem joint_lipschitz {d : ℕ} {T : ℝ} {U L : ℝ≥0}
    (u : ℝ → OriginSpace d → OriginSpace d)
    (X : ℝ → OriginSpace d → OriginSpace d)
    (hd : ∀ a s, s ∈ Icc 0 T → HasDerivWithinAt (fun r => X r a)
      (u s (X s a)) (Icc 0 T) s)
    (hb : ∀ s ∈ Icc 0 T, ∀ x, ‖u s x‖ ≤ (U : ℝ))
    (hx : ∀ s ∈ Icc 0 T, LipschitzWith L (X s)) :
    LipschitzWith (U + L) (fun p : Icc (0 : ℝ) T × OriginSpace d => X p.1.val p.2) := by
  have ht (a : OriginSpace d) : LipschitzOnWith U (fun s => X s a) (Icc 0 T) := by
    apply Convex.lipschitzOnWith_of_nnnorm_hasDerivWithin_le (convex_Icc (0 : ℝ) T) (hd a)
    intro s hs
    exact_mod_cast hb s hs (X s a)
  have htime (a : OriginSpace d) : LipschitzWith U (fun s : Icc (0 : ℝ) T => X s.val a) := by
    apply LipschitzWith.of_dist_le_mul
    intro s r
    exact (ht a).dist_le_mul s s.property r r.property
  exact LipschitzWith.uncurry htime (fun s => hx s.val s.property)

/-- A classical solution admits a jointly continuous, onto characteristic
flow. Spatial homeomorphisms are retained at every compact time. -/
theorem exists_flow {d : ℕ} {T σ : ℝ} {hT : 0 ≤ T}
    (sol : EAS.ClassicalInterval.Solution d T hT σ) :
    ∃ X : ℝ → OriginSpace d → OriginSpace d,
      (∀ a, X 0 a = a) ∧
      (∀ a, ContinuousOn (fun s => X s a) (Icc 0 T)) ∧
      (∀ a s, s ∈ Icc 0 T → HasDerivWithinAt (fun r => X r a)
        (EAS.ClassicalDensityCharacteristics.velocity sol s (X s a)) (Icc 0 T) s) ∧
      Continuous (fun p : Icc (0 : ℝ) T × OriginSpace d => X p.1.val p.2) ∧
      (∀ t ∈ Icc 0 T, Function.Surjective (X t)) := by
  obtain ⟨X, K, hX0, hXc, hXd, he⟩ := EAS.ClassicalFlowHomeomorph.exists_flow sol
  let u := EAS.ClassicalDensityCharacteristics.velocity sol
  have huc := EAS.ClassicalInterval.extend_continuous hT sol.fields.velocity_continuous
  obtain ⟨U, hU⟩ := EAS.CompactClassicalBounds.exists_uniform_norm_bound u huc.continuousOn
  let L := Real.toNNReal (Real.exp ((K : ℝ) * T))
  have hx (t : ℝ) (ht : t ∈ Icc 0 T) : LipschitzWith L (X t) := by
    obtain ⟨e, heq, hLip, _⟩ := he t ht
    have hl : Real.toNNReal (Real.exp ((K : ℝ) * t)) ≤ L :=
      Real.toNNReal_mono (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 K.coe_nonneg))
    simpa only [show (fun a => e a) = X t from funext heq] using hLip.weaken hl
  refine ⟨X, hX0, hXc, hXd, ?_, ?_⟩
  · exact (joint_lipschitz (fun s => u s) X hXd
      (fun s hs y => ((u s).norm_coe_le_norm y).trans (hU s hs)) hx).continuous
  · intro t ht
    obtain ⟨e, heq, _, _⟩ := he t ht
    simpa only [show (fun a => e a) = X t from funext heq] using e.surjective

end EAS.FlowJointContinuity

#print axioms EAS.FlowJointContinuity.exists_flow
