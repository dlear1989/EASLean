import EAS.FlowJointContinuity

namespace EAS.ClassicalTransportFlow

open MeasureTheory Set Filter
open scoped NNReal Topology BoundedContinuousFunction

/-- A single actual characteristic flow has all the properties needed
for transport estimates: jointly continuous homeomorphisms, uniformly
Lipschitz in both directions. The harmless time extension is clamped. -/
theorem exists_flow {d : ℕ} {T σ : ℝ} {hT : 0 ≤ T}
    (sol : EAS.ClassicalInterval.Solution d T hT σ) :
    ∃ (e : ℝ → (OriginSpace d ≃ₜ OriginSpace d)) (L : ℝ≥0),
      (∀ a, e 0 a = a) ∧
      Continuous (fun p : ℝ × OriginSpace d => e p.1 p.2) ∧
      (∀ a s, s ∈ Ioo 0 T → HasDerivAt (fun r => e r a)
        (EAS.ClassicalDensityCharacteristics.velocity sol s (e s a)) s) ∧
      (∀ s, LipschitzWith L (e s)) ∧ (∀ s, LipschitzWith L (e s).symm) := by
  classical
  obtain ⟨X, K, hX0, hXc, hXd, he⟩ := EAS.ClassicalFlowHomeomorph.exists_flow sol
  let u := EAS.ClassicalDensityCharacteristics.velocity sol
  have huc := EAS.ClassicalInterval.extend_continuous hT sol.fields.velocity_continuous
  obtain ⟨U, hU⟩ := EAS.CompactClassicalBounds.exists_uniform_norm_bound u huc.continuousOn
  let L := Real.toNNReal (Real.exp ((K : ℝ) * T))
  have hL (s : ℝ) (hs : s ∈ Icc 0 T) :
      Real.toNNReal (Real.exp ((K : ℝ) * s)) ≤ L :=
    Real.toNNReal_mono (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 K.coe_nonneg))
  choose E hEq hforward hback using (fun t : Icc (0 : ℝ) T => he t.val t.property)
  let e : ℝ → (OriginSpace d ≃ₜ OriginSpace d) := fun s => E (projIcc 0 T hT s)
  have hEp (s : ℝ) (a : OriginSpace d) : e s a = X (projIcc 0 T hT s) a := hEq _ a
  have hx (s : ℝ) (hs : s ∈ Icc 0 T) : LipschitzWith L (X s) := by
    have h := (hforward ⟨s, hs⟩).weaken (hL s hs)
    simpa only [show (fun a => E ⟨s, hs⟩ a) = X s from funext (hEq ⟨s, hs⟩)] using h
  have hj := EAS.FlowJointContinuity.joint_lipschitz (fun s => u s) X hXd
    (fun s hs y => ((u s).norm_coe_le_norm y).trans (hU s hs)) hx
  refine ⟨e, L, ?_, ?_, ?_, ?_, ?_⟩
  · intro a
    rw [hEp, projIcc_of_mem hT ⟨le_rfl, hT⟩]
    exact hX0 a
  · have heq : (fun p : ℝ × OriginSpace d => e p.1 p.2) =
        (fun p : ℝ × OriginSpace d => X (projIcc 0 T hT p.1) p.2) := funext (fun p => hEp _ _)
    rw [heq]
    have hp : Continuous (fun p : ℝ × OriginSpace d => (projIcc 0 T hT p.1, p.2)) :=
      ((show Continuous (projIcc (0 : ℝ) T hT) from continuous_projIcc).comp continuous_fst).prodMk continuous_snd
    exact hj.continuous.comp hp
  · intro a s hs
    have hfix (r : ℝ) (hr : r ∈ Icc 0 T) : e r a = X r a := by
      rw [hEp, projIcc_of_mem hT hr]
    have hevent : (fun r => e r a) =ᶠ[𝓝 s] (fun r => X r a) := by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with r hr
      exact hfix r ⟨hr.1.le, hr.2.le⟩
    have hd := ((hXd a s ⟨hs.1.le, hs.2.le⟩).hasDerivAt
      (Icc_mem_nhds hs.1 hs.2)).congr_of_eventuallyEq hevent
    simpa only [hfix s ⟨hs.1.le, hs.2.le⟩] using hd
  · intro s
    exact (hforward _).weaken (hL _ (projIcc 0 T hT s).property)
  · intro s
    exact (hback _).weaken (hL _ (projIcc 0 T hT s).property)

end EAS.ClassicalTransportFlow

#print axioms EAS.ClassicalTransportFlow.exists_flow
