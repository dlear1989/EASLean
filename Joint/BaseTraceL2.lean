/- Adapted from the Open Math OS audit of 5f2c2fe, bridges/TransportChecks.lean. -/
import BasePath

open MeasureTheory
open scoped ENNReal

namespace EAS.TraceL2
noncomputable section
open Set

variable {n k : ℕ} [NeZero n] {σ T : ℝ}
  {Z : EAS.MixedSobolev.StateSpace n (k + 1)}

theorem velocity_L2_initial_trace
    (hk : (n : ℝ) < 2 * k) (hs : 0 < σ) (hd : σ < (n : ℝ))
    (c : EAS.Mild.InteriorPath σ Z T) (ht : (n : ℝ) < 2 * σ)
    (hi : MemLp (Z.2.val.1 : EAS.MixedSobolev.Point n → EAS.MixedSobolev.Point n) 2 volume) :
    ∃ U : C(Icc (0 : ℝ) T, Lp (EAS.MixedSobolev.Point n) 2 (volume : Measure (EAS.MixedSobolev.Point n))),
      (∀ s, ⇑(U s) =ᵐ[volume] c.vel (s : ℝ)) ∧
      (⇑(U ⟨0, left_mem_Icc.mpr c.positive.le⟩) =ᵐ[volume]
        (Z.2.val.1 : EAS.MixedSobolev.Point n → EAS.MixedSobolev.Point n)) := by
  obtain ⟨U, hU⟩ := c.velocity_L2 hk hs hd ht hi
  refine ⟨U, hU, ?_⟩
  let s0 : Icc (0 : ℝ) T := ⟨0, left_mem_Icc.mpr c.positive.le⟩
  have hV0 : c.V (s0 : ℝ) = c.vel (s0 : ℝ) := by
    unfold EAS.Mild.InteriorPath.V
    rw [EAS.Mild.pin_eq c.positive.le s0.property]
  have hrep0 := (c.reps s0).2
  rw [c.initial, hV0] at hrep0
  exact (hU s0).trans hrep0.symm

end
end EAS.TraceL2

#print axioms EAS.TraceL2.velocity_L2_initial_trace
