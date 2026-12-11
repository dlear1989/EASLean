import Mathlib

namespace EAS

open Set

/-- A one-sided velocity estimate prevents the distance to a symmetry
plane from changing sign. The coefficient is uniform on [0,T]. -/
theorem coordinate_flow_lower {T L : ℝ} {x v : ℝ → ℝ}
    (hc : ContinuousOn x (Icc 0 T))
    (hd : ∀ s ∈ Ioo 0 T, HasDerivAt x (v s) s)
    (hb : ∀ s ∈ Ioo 0 T, -L * x s ≤ v s)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    x 0 * Real.exp (-(L * t)) ≤ x t := by
  let q := fun s => Real.exp (L * s) * x s
  have he (s : ℝ) : HasDerivAt (fun r => L * r) L s := by
    simpa using (hasDerivAt_id s).const_mul L
  have hq (s : ℝ) (hs : s ∈ Ioo 0 T) :
      HasDerivAt q (Real.exp (L * s) * L * x s + Real.exp (L * s) * v s) s :=
    (he s).exp.mul (hd s hs)
  have hcq : ContinuousOn q (Icc 0 T) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hc
  have hmono : MonotoneOn q (Icc 0 T) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 T) hcq
    · intro s hs
      rw [interior_Icc] at hs
      exact (hq s hs).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      rw [(hq s hs).deriv, mul_assoc, ← mul_add]
      exact mul_nonneg (Real.exp_pos _).le (by linarith [hb s hs])
  have h := hmono (show (0 : ℝ) ∈ Icc 0 T from ⟨le_rfl, ht.1.trans ht.2⟩) ht ht.1
  change Real.exp (L * 0) * x 0 ≤ Real.exp (L * t) * x t at h
  rw [mul_zero, Real.exp_zero, one_mul, mul_comm (Real.exp (L * t))] at h
  rw [Real.exp_neg, ← div_eq_mul_inv]
  exact (div_le_iff₀ (Real.exp_pos _)).mpr h

/-- Apply the previous
lemma to x², using |v| ≤ L |x| on either side of the plane. -/
theorem flow_coordinate_ne_zero {T L : ℝ} {x v : ℝ → ℝ}
    (hc : ContinuousOn x (Icc 0 T)) (h0 : x 0 ≠ 0)
    (hd : ∀ s ∈ Ioo 0 T, HasDerivAt x (v s) s)
    (hb : ∀ s ∈ Ioo 0 T, |v s| ≤ L * |x s|)
    {t : ℝ} (ht : t ∈ Icc 0 T) : x t ≠ 0 := by
  have hs (s : ℝ) (h : s ∈ Ioo 0 T) :
      HasDerivAt (fun r => x r * x r) (v s * x s + x s * v s) s :=
    (hd s h).mul (hd s h)
  have hlow (s : ℝ) (h : s ∈ Ioo 0 T) :
      -(2 * L) * (x s * x s) ≤ v s * x s + x s * v s := by
    have hu := mul_le_mul_of_nonneg_right (hb s h) (abs_nonneg (x s))
    rw [← abs_mul, mul_assoc, ← sq, sq_abs] at hu
    linarith [neg_le_abs (v s * x s)]
  have he := coordinate_flow_lower (L := 2 * L) (x := fun r => x r * x r)
    (v := fun s => v s * x s + x s * v s) (hc.mul hc) hs hlow ht
  have hp : 0 < x 0 * x 0 := by simpa only [sq] using sq_pos_of_ne_zero h0
  have htpos : 0 < x t * x t := lt_of_lt_of_le (mul_pos hp (Real.exp_pos _)) he
  intro hz
  rw [hz, zero_mul] at htpos
  exact lt_irrefl _ htpos

theorem flow_positive_halfspace {T L : ℝ} {x v : ℝ → ℝ}
    (hc : ContinuousOn x (Icc 0 T)) (h0 : 0 < x 0)
    (hd : ∀ s ∈ Ioo 0 T, HasDerivAt x (v s) s)
    (hb : ∀ s ∈ Ioo 0 T, |v s| ≤ L * |x s|)
    {t : ℝ} (ht : t ∈ Icc 0 T) : 0 < x t := by
  by_contra! h
  have hct := hc.mono (show Icc 0 t ⊆ Icc 0 T from
    fun _ hy => ⟨hy.1, hy.2.trans ht.2⟩)
  obtain ⟨s, hs, hz⟩ := intermediate_value_Icc' ht.1 hct
    (show (0 : ℝ) ∈ Icc (x t) (x 0) from ⟨h, h0.le⟩)
  exact flow_coordinate_ne_zero hc h0.ne' hd hb
    (show s ∈ Icc 0 T from ⟨hs.1, hs.2.trans ht.2⟩) hz

end EAS
