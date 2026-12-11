import Mathlib

namespace EAS

open Set

/-- Extend the integrand by endpoint values to use the ordinary FTC. -/
private theorem continuation_primitive {T : ℝ} (hT : 0 ≤ T)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 T)) :
    ∃ F : ℝ → ℝ, Continuous F ∧
      (∀ t ∈ Icc 0 T, F t = ∫ s in (0 : ℝ)..t, f s) ∧
      (∀ t ∈ Ioo 0 T, HasDerivAt F (f t) t) := by
  let p : ℝ → ℝ := fun x => max 0 (min x T)
  have hp : Continuous p := continuous_const.max (continuous_id.min continuous_const)
  have hmem (x : ℝ) : p x ∈ Icc 0 T :=
    ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩
  have hfix (x : ℝ) (hx : x ∈ Icc 0 T) : p x = x := by
    simp only [p, min_eq_left hx.2, max_eq_right hx.1]
  have hc : Continuous (fun x => f (p x)) := by
    apply continuous_iff_continuousOn_univ.mpr
    exact hf.comp hp.continuousOn (fun x _ => hmem x)
  let F : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, f (p s)
  have hd (t : ℝ) : HasDerivAt F (f (p t)) t :=
    (intervalIntegral.integral_hasStrictDerivAt_right
      (hc.intervalIntegrable 0 t) (hc.stronglyMeasurableAtFilter _ _)
      hc.continuousAt).hasDerivAt
  refine ⟨F, continuous_iff_continuousAt.mpr (fun x => (hd x).continuousAt), ?_, ?_⟩
  · intro t ht
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le ht.1] at hx
    exact congrArg f (hfix x ⟨hx.1, hx.2.trans ht.2⟩)
  · intro t ht
    simpa only [hfix t ⟨ht.1.le, ht.2.le⟩] using hd t

/-- Variable-coefficient comparison on a compact interval. -/
theorem continuation_differential {T : ℝ} {a z : ℝ → ℝ}
    (ha : ContinuousOn a (Icc 0 T)) (hz : ContinuousOn z (Icc 0 T))
    (hd : ∀ s ∈ Ioo 0 T, DifferentiableAt ℝ z s)
    (hle : ∀ s ∈ Ioo 0 T, deriv z s ≤ a s * z s)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    z t ≤ z 0 * Real.exp (∫ s in (0 : ℝ)..t, a s) := by
  have hT := ht.1.trans ht.2
  obtain ⟨F, hc, heq, hF⟩ := continuation_primitive hT ha
  let q : ℝ → ℝ := fun s => Real.exp (-F s) * z s
  have hq : ContinuousOn q (Icc 0 T) :=
    (Real.continuous_exp.comp hc.neg).continuousOn.mul hz
  have hqd (s : ℝ) (hs : s ∈ Ioo 0 T) :
      HasDerivAt q (Real.exp (-F s) * (-a s) * z s +
        Real.exp (-F s) * deriv z s) s :=
    (hF s hs).neg.exp.mul (hd s hs).hasDerivAt
  have hmono : AntitoneOn q (Icc 0 T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hq
    · intro s hs
      rw [interior_Icc] at hs
      exact (hqd s hs).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      rw [(hqd s hs).deriv]
      calc
        _ = Real.exp (-F s) * (deriv z s - a s * z s) := by ring
        _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
          (sub_nonpos.mpr (hle s hs))
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have h := hmono h0 ht ht.1
  change Real.exp (-F t) * z t ≤ Real.exp (-F 0) * z 0 at h
  have hf0 : F 0 = 0 := by simp [heq 0 h0]
  rw [hf0, neg_zero, Real.exp_zero, one_mul, Real.exp_neg,
    mul_comm, ← div_eq_mul_inv] at h
  rw [← heq t ht]
  exact (div_le_iff₀ (Real.exp_pos _)).mp h

/-- Integral Grönwall. The quantity y need only be continuous. -/
theorem continuation_integral {T A : ℝ} {a y : ℝ → ℝ}
    (ha : ContinuousOn a (Icc 0 T)) (hy : ContinuousOn y (Icc 0 T))
    (hpos : ∀ s ∈ Icc 0 T, 0 ≤ a s)
    (hle : ∀ s ∈ Icc 0 T, y s ≤ A + ∫ x in (0 : ℝ)..s, a x * y x)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    y t ≤ A * Real.exp (∫ s in (0 : ℝ)..t, a s) := by
  have hT := ht.1.trans ht.2
  obtain ⟨F, hc, heq, hF⟩ := continuation_primitive hT
    (f := fun s => a s * y s) (ha.mul hy)
  let z : ℝ → ℝ := fun s => F s + A
  have hz : ContinuousOn z (Icc 0 T) := (hc.add continuous_const).continuousOn
  have hbound (s : ℝ) (hs : s ∈ Icc 0 T) : y s ≤ z s := by
    unfold z
    rw [heq s hs, add_comm]
    exact hle s hs
  have hd (s : ℝ) (hs : s ∈ Ioo 0 T) : HasDerivAt z (a s * y s) s :=
    (hF s hs).add_const A
  have hle' (s : ℝ) (hs : s ∈ Ioo 0 T) : deriv z s ≤ a s * z s := by
    have hm : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le⟩
    rw [(hd s hs).deriv]
    exact mul_le_mul_of_nonneg_left (hbound s hm) (hpos s hm)
  have hz0 : z 0 = A := by simp [z, heq 0 ⟨le_rfl, hT⟩]
  have h := continuation_differential ha hz
    (fun s hs => (hd s hs).differentiableAt) hle' ht
  rw [hz0] at h
  exact (hbound t ht).trans h

/-- Apply the combined transport estimate with P = ‖∇ρ‖∞, H = ‖D²u‖∞,
U = ‖∇u‖∞ and a uniform bound L on the integral of C(1+U). -/
theorem continuation_PH {T C L : ℝ} {P H U : ℝ → ℝ}
    (hC : 0 ≤ C) (hU : ContinuousOn U (Icc 0 T))
    (hP : ContinuousOn P (Icc 0 T)) (hH : ContinuousOn H (Icc 0 T))
    (hu : ∀ s ∈ Icc 0 T, 0 ≤ U s) (hp : 0 ≤ P 0) (hh : 0 ≤ H 0)
    (hest : ∀ s ∈ Icc 0 T, 1 + P s + H s ≤ 1 + P 0 + H 0 +
      ∫ x in (0 : ℝ)..s, C * (1 + U x) * (1 + P x + H x))
    {t : ℝ} (ht : t ∈ Icc 0 T)
    (hL : (∫ x in (0 : ℝ)..t, C * (1 + U x)) ≤ L) :
    P t + H t ≤ (1 + P 0 + H 0) * Real.exp L - 1 := by
  have ha : ContinuousOn (fun s => C * (1 + U s)) (Icc 0 T) :=
    continuousOn_const.mul (continuousOn_const.add hU)
  have hy : ContinuousOn (fun s => 1 + P s + H s) (Icc 0 T) :=
    (continuousOn_const.add hP).add hH
  have h := continuation_integral (A := 1 + P 0 + H 0) ha hy
    (fun s hs => mul_nonneg hC (add_nonneg zero_le_one (hu s hs))) hest ht
  have hb := h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hL)
    (show 0 ≤ 1 + P 0 + H 0 by linarith))
  linarith

end EAS
