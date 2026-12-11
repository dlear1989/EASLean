import Mathlib

namespace EAS

open Set

/-- A scalar quantity with zero derivative in the interior is conserved
even at the endpoints. This includes the degenerate interval T = 0. -/
private theorem conserved_on_interval {T : ℝ} {q : ℝ → ℝ}
    (hc : ContinuousOn q (Icc 0 T))
    (hd : ∀ s ∈ Ioo 0 T, HasDerivAt q 0 s)
    {t : ℝ} (ht : t ∈ Icc 0 T) : q t = q 0 := by
  have hdiff : DifferentiableOn ℝ q (interior (Icc 0 T)) := by
    rw [interior_Icc]
    exact fun s hs => (hd s hs).differentiableAt.differentiableWithinAt
  have hinc : MonotoneOn q (Icc 0 T) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 T) hc hdiff
    intro s hs
    rw [interior_Icc] at hs
    exact (hd s hs).deriv.ge
  have hdec : AntitoneOn q (Icc 0 T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hc hdiff
    intro s hs
    rw [interior_Icc] at hs
    exact (hd s hs).deriv.le
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
  exact le_antisymm (hdec h0 ht ht.1) (hinc h0 ht ht.1)

section
variable {T : ℝ} {r D : ℝ → ℝ}
variable (hr : ContinuousOn r (Icc 0 T))
variable (hD : ContinuousOn D (Icc 0 T))
variable (hODE : ∀ s ∈ Ioo 0 T, HasDerivAt r (-(D s) * r s) s)

include hr hD hODE in
/-- Density along one characteristic, with D the divergence along it. -/
theorem density_along_flow {t : ℝ} (ht : t ∈ Icc 0 T) :
    r t = r 0 * Real.exp (-(∫ s in (0 : ℝ)..t, D s)) := by
  have hT := ht.1.trans ht.2
  let p : ℝ → ℝ := fun x => max 0 (min x T)
  have hp : Continuous p := continuous_const.max (continuous_id.min continuous_const)
  have hmem (x : ℝ) : p x ∈ Icc 0 T :=
    ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩
  have hfix (x : ℝ) (hx : x ∈ Icc 0 T) : p x = x := by
    simp only [p, min_eq_left hx.2, max_eq_right hx.1]
  have hc : Continuous (fun x => D (p x)) := by
    apply continuous_iff_continuousOn_univ.mpr
    exact hD.comp hp.continuousOn (fun x _ => hmem x)
  let A : ℝ → ℝ := fun x => ∫ s in (0 : ℝ)..x, D (p s)
  have hA (x : ℝ) : HasDerivAt A (D (p x)) x :=
    (intervalIntegral.integral_hasStrictDerivAt_right
      (hc.intervalIntegrable 0 x) (hc.stronglyMeasurableAtFilter _ _)
      hc.continuousAt).hasDerivAt
  have hAc : Continuous A := continuous_iff_continuousAt.mpr
    (fun x => (hA x).continuousAt)
  let q : ℝ → ℝ := fun x => Real.exp (A x) * r x
  have hqc : ContinuousOn q (Icc 0 T) :=
    (Real.continuous_exp.comp hAc).continuousOn.mul hr
  have hqd (s : ℝ) (hs : s ∈ Ioo 0 T) : HasDerivAt q 0 s := by
    have hAs : HasDerivAt A (D s) s := by
      simpa only [hfix s ⟨hs.1.le, hs.2.le⟩] using hA s
    have hd := hAs.exp.mul (hODE s hs)
    rw [show Real.exp (A s) * D s * r s + Real.exp (A s) * (-D s * r s) = 0
      by ring] at hd
    exact hd
  have he := conserved_on_interval hqc hqd ht
  have hAt : A t = ∫ s in (0 : ℝ)..t, D s := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ht.1] at hs
    exact congrArg D (hfix s ⟨hs.1, hs.2.trans ht.2⟩)
  have hA0 : A 0 = 0 := by simp [A]
  change Real.exp (A t) * r t = Real.exp (A 0) * r 0 at he
  rw [hA0, Real.exp_zero, one_mul] at he
  rw [← hAt, Real.exp_neg, ← div_eq_mul_inv]
  exact (eq_div_iff (Real.exp_pos _).ne').mpr (by rw [mul_comm]; exact he)

include hr hD hODE in
theorem density_flow_nonneg (h0 : 0 ≤ r 0) {t : ℝ} (ht : t ∈ Icc 0 T) :
    0 ≤ r t := by
  rw [density_along_flow hr hD hODE ht]
  exact mul_nonneg h0 (Real.exp_pos _).le

include hr hD hODE in
theorem density_flow_pos (h0 : 0 < r 0) {t : ℝ} (ht : t ∈ Icc 0 T) :
    0 < r t := by
  rw [density_along_flow hr hD hODE ht]
  exact mul_pos h0 (Real.exp_pos _)

include hr hD hODE in
/-- A uniform upper bound from an integrated compression bound. -/
theorem density_flow_bound {M L t : ℝ} (ht : t ∈ Icc 0 T)
    (hM : |r 0| ≤ M) (hL : -(∫ s in (0 : ℝ)..t, D s) ≤ L) :
    |r t| ≤ M * Real.exp L := by
  rw [density_along_flow hr hD hODE ht, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul hM (Real.exp_le_exp.mpr hL) (Real.exp_pos _).le
    ((abs_nonneg _).trans hM)

include hr hODE in
/-- J denotes the Jacobian determinant along the same trajectory. -/
theorem density_times_jacobian {J : ℝ → ℝ}
    (hc : ContinuousOn J (Icc 0 T)) (hinit : J 0 = 1)
    (hJ : ∀ s ∈ Ioo 0 T, HasDerivAt J (D s * J s) s)
    {t : ℝ} (ht : t ∈ Icc 0 T) : r t * J t = r 0 := by
  have hd (s : ℝ) (hs : s ∈ Ioo 0 T) :
      HasDerivAt (fun x => r x * J x) 0 s := by
    have h := (hODE s hs).mul (hJ s hs)
    rw [show -D s * r s * J s + r s * (D s * J s) = 0 by ring] at h
    exact h
  have he := conserved_on_interval (q := fun x => r x * J x) (hr.mul hc) hd ht
  simpa only [hinit, mul_one] using he

end
end EAS
