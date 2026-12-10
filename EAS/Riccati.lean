import Mathlib

namespace EAS

open Set

/-- Scalar comparison on a compact interval of classical existence. -/
theorem riccati_time_bound {g dg : ℝ → ℝ} {t : ℝ}
    (ht : 0 ≤ t) (hc : ContinuousOn g (Icc 0 t))
    (hneg : ∀ s ∈ Icc 0 t, g s < 0)
    (hd : ∀ s ∈ Ioo 0 t, HasDerivAt g (dg s) s)
    (hr : ∀ s ∈ Ioo 0 t, dg s ≤ -(g s)^2) :
    t ≤ 1 / (-g 0) - 1 / (-g t) ∧ t < 1 / (-g 0) := by
  let F : ℝ → ℝ := fun s => s - 1 / g s
  have hF : ContinuousOn F (Icc 0 t) :=
    continuousOn_id.sub (continuousOn_const.div hc (fun s hs => (hneg s hs).ne))
  have hder (s : ℝ) (hs : s ∈ Ioo 0 t) :
      HasDerivAt F (1 + dg s / (g s)^2) s := by
    have hn : g s ≠ 0 := (hneg s ⟨hs.1.le, hs.2.le⟩).ne
    have hraw :
        HasDerivAt F
          (1 - (0 * g s - 1 * dg s) / (g s)^2) s :=
      (hasDerivAt_id s).sub ((hasDerivAt_const s (1 : ℝ)).div (hd s hs) hn)
    simpa only [zero_mul, one_mul, zero_sub, neg_div, sub_neg_eq_add] using hraw
  have hmono : AntitoneOn F (Icc 0 t) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 t) hF
    · intro s hs
      rw [interior_Icc] at hs
      exact (hder s hs).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      rw [(hder s hs).deriv]
      have hp := sq_pos_of_ne_zero ((hneg s ⟨hs.1.le, hs.2.le⟩).ne)
      have hq : dg s / (g s)^2 ≤ -1 := (div_le_iff₀ hp).2 (by linarith [hr s hs])
      linarith
  have htmem : t ∈ Icc 0 t := ⟨ht, le_rfl⟩
  have hcomp := hmono (show 0 ∈ Icc 0 t from ⟨le_rfl, ht⟩) htmem ht
  change t - 1 / g t ≤ 0 - 1 / g 0 at hcomp
  have hp : 0 < 1 / (-g t) := one_div_pos.mpr (neg_pos.mpr (hneg t htmem))
  simp only [div_neg] at hp ⊢
  constructor <;> linarith

end EAS
