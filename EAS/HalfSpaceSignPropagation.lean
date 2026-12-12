import Mathlib
import EAS.Continuation

namespace EAS.HalfSpaceSignPropagation

open Set MeasureTheory

/-- Removing the damping factor gives a lower bound for a nonpositive source. -/
theorem remove_damping_lower
    {t C : ℝ} {m w : ℝ → ℝ}
    (ht : 0 ≤ t) (hC : 0 ≤ C)
    (hm : ∀ s ∈ Icc 0 t, m s ≤ 0)
    (hw : ∀ s ∈ Icc 0 t, w s ≤ 1)
    (hi : IntervalIntegrable (fun s => C * m s) volume 0 t)
    (hiw : IntervalIntegrable (fun s => w s * (C * m s)) volume 0 t) :
    (∫ s in (0 : ℝ)..t, C * m s) ≤
      ∫ s in (0 : ℝ)..t, w s * (C * m s) := by
  apply intervalIntegral.integral_mono_on ht hi hiw
  intro s hs
  have hn : C * m s ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hC (hm s hs)
  simpa only [one_mul] using mul_le_mul_of_nonpos_right (hw s hs) hn

/-- Grönwall applied to minus the spatial infimum. -/
theorem envelope_nonneg
    {T C : ℝ} {m : ℝ → ℝ}
    (hC : 0 ≤ C) (hc : ContinuousOn m (Icc 0 T))
    (hlower : ∀ t ∈ Icc 0 T, (∫ s in (0 : ℝ)..t, C * m s) ≤ m t)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    0 ≤ m t := by
  have hin (r : ℝ) (hr : r ∈ Icc 0 T) :
      -m r ≤ 0 + ∫ s in (0 : ℝ)..r, C * (-m s) := by
    simp only [zero_add, mul_neg, intervalIntegral.integral_neg]
    exact neg_le_neg (hlower r hr)
  have h := EAS.continuation_integral
    (T := T) (A := 0) (a := fun _ => C) (y := fun s => -m s)
    continuousOn_const hc.neg (fun _ _ => hC) hin ht
  simpa only [zero_mul, neg_nonpos] using h

/-- The trajectory estimate and surjectivity imply the sign throughout H. -/
theorem sign_of_trajectory_estimate
    {H : Type*} [Nonempty H] {T C : ℝ}
    (v : ℝ → H → ℝ) (X : ℝ → H → H)
    (p : H → ℝ → ℝ) (w : H → ℝ → ℝ → ℝ)
    (m : ℝ → ℝ)
    (hC : 0 ≤ C)
    (hm : ∀ t ∈ Icc 0 T, m t = sInf (Set.range (v t)))
    (hb : ∀ t ∈ Icc 0 T, BddBelow (Set.range (v t)))
    (hc : ContinuousOn m (Icc 0 T))
    (hm0 : ∀ t ∈ Icc 0 T, m t ≤ 0)
    (honto : ∀ t ∈ Icc 0 T, Function.Surjective (X t))
    (hp : ∀ a t, t ∈ Icc 0 T → 0 ≤ p a t)
    (hw : ∀ a t, t ∈ Icc 0 T → ∀ s ∈ Icc 0 t, w a t s ≤ 1)
    (hi : ∀ t ∈ Icc 0 T,
      IntervalIntegrable (fun s => C * m s) volume 0 t)
    (hiw : ∀ a t, t ∈ Icc 0 T →
      IntervalIntegrable (fun s => w a t s * (C * m s)) volume 0 t)
    (htraj : ∀ a t, t ∈ Icc 0 T →
      p a t + (∫ s in (0 : ℝ)..t, w a t s * (C * m s)) ≤ v t (X t a)) :
    ∀ t ∈ Icc 0 T, ∀ x, 0 ≤ v t x := by
  have hlower (t : ℝ) (ht : t ∈ Icc 0 T) :
      (∫ s in (0 : ℝ)..t, C * m s) ≤ m t := by
    rw [hm t ht]
    apply le_csInf (Set.range_nonempty (v t))
    rintro z ⟨x, rfl⟩
    obtain ⟨a, ha⟩ := honto t ht x
    have h := remove_damping_lower ht.1 hC
      (m := m) (w := w a t)
      (fun s hs => hm0 s ⟨hs.1, hs.2.trans ht.2⟩)
      (hw a t ht) (hi t ht) (hiw a t ht)
    have htraj' := htraj a t ht
    rw [ha] at htraj'
    linarith [hp a t ht]
  intro t ht x
  have hnon := envelope_nonneg hC hc hlower ht
  rw [hm t ht] at hnon
  exact hnon.trans (csInf_le (hb t ht) ⟨x, rfl⟩)

end EAS.HalfSpaceSignPropagation

#print axioms EAS.HalfSpaceSignPropagation.remove_damping_lower
#print axioms EAS.HalfSpaceSignPropagation.envelope_nonneg
#print axioms EAS.HalfSpaceSignPropagation.sign_of_trajectory_estimate
