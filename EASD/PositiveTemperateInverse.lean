/- Adaptation of Mathlib's proof for real powers of the Bessel weight.
The argument below allows any temperate positive denominator with a fixed lower bound. -/
import Mathlib.Analysis.Distribution.TemperateGrowth

open Set

namespace EAS.HomogeneousEmbedding

/-- Real powers preserve temperate growth when the scalar argument stays above one. -/
theorem rpow_temperate_of_one_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : f.HasTemperateGrowth) (h1 : ∀ x, 1 ≤ f x) (r : ℝ) :
    (fun x => (f x) ^ r).HasTemperateGrowth := by
  set t := {y : ℝ | 1 / 2 < y}
  have ht : Set.range f ⊆ t := by
    rintro - ⟨x, rfl⟩
    exact lt_of_lt_of_le (by norm_num : (1 / 2 : ℝ) < 1) (h1 x)
  have hdiff : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : ℝ => x ^ r) t :=
    contDiffOn_fun_id.rpow_const_of_ne fun x hx =>
      (lt_trans (by norm_num : (0 : ℝ) < 1 / 2) hx).ne'
  have hunique : UniqueDiffOn ℝ t := (isOpen_lt' (1 / 2)).uniqueDiffOn
  apply Function.HasTemperateGrowth.comp' ht hunique hdiff _ hf
  intro N
  /- Since `x ^ r` for negative `r` blows up near the origin (and we can't take
  `t := {y : ℝ | 1 / 2 < y}`), we have to choose `k` later than `N - r` times some factor depending
  on `t`. -/
  obtain ⟨k, hk⟩ := exists_nat_ge (max r <| (N - r) * Real.log 2 / (Real.log (3 / 2)))
  have hk₁ : r ≤ k := le_sup_left.trans hk
  have hk₂ : Real.log 2 * (N - r) ≤ (Real.log (3 / 2)) * k := by
    have := le_sup_right.trans hk
    field_simp at this
    grind
  use k, ∑ k ∈ Finset.range (N + 1), ‖Polynomial.eval r (descPochhammer ℝ k)‖, by positivity
  intro n hn x hx
  have : ContDiffAt ℝ n (fun x ↦ x ^ r) x :=
    Real.contDiffAt_rpow_const <| Or.inl (lt_trans (by norm_num : (0 : ℝ) < 1 / 2) hx).ne'
  -- We calculate the derivative of `x ^ r`.
  rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin,
    iteratedDerivWithin_eq_iteratedDeriv hunique this hx, iteratedDeriv_eq_iterate,
    Real.iter_deriv_rpow_const, norm_mul]
  gcongr 1
  · have : n ∈ Finset.range (N + 1) := by grind
    apply Finset.single_le_sum (fun _ _ ↦ by positivity) this
  -- It remains to show that `‖x ^ (r - n)‖ ≤ (1 + ‖x‖) ^ k`:
  have hx' : 1 / 2 < x := by simpa [t] using hx
  have hx'' : 0 < x := lt_of_lt_of_le (by norm_num) hx'.le
  simp only [Real.norm_eq_abs]
  apply (Real.abs_rpow_le_abs_rpow _ _).trans
  -- We consider the two cases `n ≤ r` and `r < n`.
  by_cases! h : 0 ≤ r - n
  · have : r - n ≤ k := by simpa using hk₁.trans (by simp)
    rw [← Real.rpow_natCast]
    exact (Real.rpow_le_rpow (by positivity) (by simp) h).trans
      (Real.rpow_le_rpow_of_exponent_le (by simp) this)
  have h : 0 < n - r := by grind
  calc
    /- In the case `0 < n - r`, we need the factor `Real.log 2 / (Real.log (3 / 2))` to control
    the growth near `‖x‖ = 1/2`. -/
    _ = x ^ (-(n - r)) := by
      rw [neg_sub]
      congr
      simpa using hx''.le
    _ ≤ (2 : ℝ) ^ (n - r) := by
      simp only [one_div, Set.mem_ofPred_eq, t] at hx
      rw [Real.rpow_neg_eq_inv_rpow]
      gcongr
      exact ((inv_lt_comm₀ hx'' (by norm_num)).mpr hx).le
    _ = Real.exp (Real.log 2 * (n - r)) := by
      rw [Real.rpow_def_of_pos]
      norm_num
    _ ≤ Real.exp (Real.log (3 / 2) * k) := by
      gcongr 1
      apply le_trans _ hk₂
      gcongr
    _ ≤ (3 / 2) ^ k := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos]
      norm_num
    _ ≤ _ := by
      gcongr
      grind


/-- A uniformly positive temperate scalar function has a temperate reciprocal.
This permits a regularized homogeneous symbol denominator, with no singularity at zero. -/
theorem inv_temperate_of_lower_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : f.HasTemperateGrowth) {c : ℝ} (hc : 0 < c)
    (hmin : ∀ x, c ≤ f x) : (fun x => (f x)⁻¹).HasTemperateGrowth := by
  have hs : (fun x => c⁻¹ * f x).HasTemperateGrowth :=
    (Function.HasTemperateGrowth.const c⁻¹).mul hf
  have hs1 (x : E) : 1 ≤ c⁻¹ * f x := by
    rw [inv_mul_eq_div, le_div_iff₀ hc]
    simpa using hmin x
  have h := (Function.HasTemperateGrowth.const c⁻¹).mul
    (rpow_temperate_of_one_le hs hs1 (-1))
  convert h using 1
  funext x
  change (f x)⁻¹ = c⁻¹ * (c⁻¹ * f x) ^ (-1 : ℝ)
  rw [Real.rpow_neg_one, mul_inv_rev, inv_inv]
  calc
    (f x)⁻¹ = (c⁻¹ * c) * (f x)⁻¹ := by rw [inv_mul_cancel₀ hc.ne', one_mul]
    _ = c⁻¹ * ((f x)⁻¹ * c) := by ring

end EAS.HomogeneousEmbedding

#print axioms EAS.HomogeneousEmbedding.rpow_temperate_of_one_le
#print axioms EAS.HomogeneousEmbedding.inv_temperate_of_lower_bound
