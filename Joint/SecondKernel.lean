import EAS.AlignmentCbOne
namespace EAS.Second
open MeasureTheory Set Metric
open scoped NNReal
noncomputable section
variable {d : ℕ} {σ : ℝ} {M U : ℝ} {K H R : ℝ≥0}
local notation "X" => OriginSpace d

/-- A nonsingular tail agreeing with the power outside the unit ball. -/
def cap (x : X) := max ‖x‖ 1
def tail (σ : ℝ) (x : X) := cap x ^ (-σ)
def row (i : Fin (d+1)) (σ : ℝ) (x : X) := (x i / cap x) * tail (σ+1) x

lemma cap_one (x : X) : 1 ≤ cap x := le_max_right _ _
lemma cap_pos (x : X) : 0 < cap x := lt_of_lt_of_le zero_lt_one (cap_one x)
lemma cap_sub (x y : X) : |cap x - cap y| ≤ ‖x-y‖ :=
  (abs_max_sub_max_le_abs _ _ _).trans (abs_norm_sub_norm_le x y)

lemma tail_le (hs : 0 ≤ σ) (x : X) : |tail σ x| ≤ 1 := by
  unfold tail
  rw [abs_of_nonneg (Real.rpow_nonneg (cap_pos x).le _)]
  exact Real.rpow_le_one_of_one_le_of_nonpos (cap_one x) (neg_nonpos.mpr hs)

lemma tail_sub (hs : 0 ≤ σ) (x y : X) :
    |tail σ x - tail σ y| ≤ σ * ‖x-y‖ := by
  have ha (r : ℝ) (hr : r ∈ Ici (1:ℝ)) :
      HasDerivWithinAt (fun t : ℝ => t ^ (-σ)) (-σ * r ^ (-σ - 1)) (Ici 1) r :=
    (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt (lt_of_lt_of_le zero_lt_one hr)))).hasDerivWithinAt
  have hb (r : ℝ) (hr : r ∈ Ici (1:ℝ)) : ‖-σ * r ^ (-σ - 1)‖ ≤ σ := by
    rw [Real.norm_eq_abs,abs_mul,abs_neg,abs_of_nonneg hs,
      abs_of_nonneg (Real.rpow_nonneg (zero_le_one.trans (mem_Ici.mp hr)) _)]
    exact mul_le_of_le_one_right hs (Real.rpow_le_one_of_one_le_of_nonpos hr (by linarith))
  have h := (convex_Ici (1:ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le ha hb
    (mem_Ici.mpr (cap_one y)) (mem_Ici.mpr (cap_one x))
  rw [Real.norm_eq_abs,Real.norm_eq_abs] at h
  exact h.trans (mul_le_mul_of_nonneg_left (cap_sub x y) hs)

lemma coord (x : X) (i : Fin (d+1)) : |x i| ≤ ‖x‖ := by
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i

lemma ratio (x : X) (i : Fin (d+1)) : |x i / cap x| ≤ 1 := by
  rw [abs_div,abs_of_pos (cap_pos x)]
  exact (div_le_one (cap_pos x)).mpr ((coord x i).trans (le_max_left _ _))

lemma product_sub {a b c e A B C D : ℝ}
    (hac : |a-c| ≤ A) (hb : |b| ≤ B) (hc : |c| ≤ C) (hbe : |b-e| ≤ D) :
    |a*b-c*e| ≤ A*B + C*D := by
  rw [show a*b-c*e = (a-c)*b+c*(b-e) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul hac hb (abs_nonneg _) ((abs_nonneg _).trans hac))
    (mul_le_mul hc hbe (abs_nonneg _) ((abs_nonneg _).trans hc))

lemma ratio_sub (x y : X) (i : Fin (d+1)) :
    |x i / cap x - y i / cap y| ≤ 2 * ‖x-y‖ := by
  have hx := cap_pos x
  have hy := cap_pos y
  have e : x i / cap x - y i / cap y =
      ((x i - y i) - (y i / cap y)*(cap x - cap y)) / cap x := by
    field_simp
    ring
  rw [e,abs_div,abs_of_pos hx]
  apply (div_le_self (abs_nonneg _) (cap_one x)).trans
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,two_mul]
  exact add_le_add (by simpa using coord (x-y) i)
    ((mul_le_of_le_one_left (abs_nonneg _) (ratio y i)).trans (cap_sub x y))

lemma row_le (i : Fin (d+1)) (hs : 0 ≤ σ) (x : X) : |row i σ x| ≤ 1 := by
  rw [row,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (ratio x i)).trans (tail_le (by linarith) x)

lemma row_sub (i : Fin (d+1)) (hs : 0 ≤ σ) (x y : X) :
    |row i σ x - row i σ y| ≤ (σ+3)*‖x-y‖ := by
  refine (product_sub (ratio_sub x y i) (tail_le (σ:=σ+1) (by linarith) x)
    (ratio y i) (tail_sub (by linarith) x y)).trans ?_
  exact le_of_eq (by ring)

lemma row_eq (i : Fin (d+1)) (σ : ℝ) (x : X) :
    row i σ x = x i / cap x ^ (σ+2) := by
  rw [row,tail,Real.rpow_neg (cap_pos x).le,show σ+2 = (σ+1)+1 by ring,
    Real.rpow_add (cap_pos x) (σ+1) 1, Real.rpow_one]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

end
end EAS.Second
#print axioms EAS.Second.row_sub
