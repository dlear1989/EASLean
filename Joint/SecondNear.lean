import SecondKernel
namespace EAS.Second
open MeasureTheory Set Metric
open scoped NNReal
noncomputable section
variable {d : ℕ} {σ : ℝ} {M U : ℝ} {K H R : ℝ≥0}
local notation "X" => OriginSpace d

open AlignmentIntegrability

lemma lip {f : X → ℝ} (h : LipschitzWith K f) (x y : X) :
    |f x-f y| ≤ (K:ℝ)*‖x-y‖ := by
  simpa only [Real.dist_eq, dist_eq_norm,Real.norm_eq_abs] using h.dist_le_mul x y

lemma increment {v : X → ℝ} {D : X → X →L[ℝ] ℝ}
    (hv : ∀ x, HasFDerivAt v (D x) x) (hD : LipschitzWith H D) (x y z : X) :
    |(v (x-z)-v x)-(v (y-z)-v y)| ≤ ((H:ℝ)*‖x-y‖)*‖z‖ := by
  let f (w : X) := v (x-w) - v (y-w)
  have ha (w : X) : HasFDerivAt f (-(D (x-w) - D (y-w))) w := by
    have h (a : X) := (hv (a-w)).comp w ((hasFDerivAt_id (𝕜 := ℝ) w).const_sub a)
    convert (h x).sub (h y) using 1 <;> first | rfl | (ext t; simp; ring)
  have hb (w : X) : ‖-(D (x-w) - D (y-w))‖ ≤ (H:ℝ)*‖x-y‖ := by
    rw [norm_neg]
    simpa only [dist_eq_norm, sub_sub_sub_cancel_right] using hD.dist_le_mul (x-w) (y-w)
  have h := (convex_univ (𝕜 := ℝ) (E := X)).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun w _ => (ha w).hasFDerivWithinAt) (fun w _ => hb w) (mem_univ 0) (mem_univ z)
  simp only [f,Real.norm_eq_abs, sub_zero] at h
  rwa [sub_sub_sub_comm] at h

def farG (i : Fin (d+1)) (σ : ℝ) (ρ v : X → ℝ) (x w : X) :=
  row i σ (x-w) * (v w - v x) * ρ w

lemma nearG_eq (i : Fin (d+1)) (σ : ℝ) (ρ v : X → ℝ) (x z : X) :
    gradientTerm i σ ρ v x (x-z) - farG i σ ρ v x (x-z) =
    z i * ((v (x-z)-v x) * ρ (x-z)) *
      ((‖z‖ ^ (σ+2))⁻¹ - (cap z ^ (σ+2))⁻¹) := by
  rw [gradientTerm,farG,sub_sub_self,row_eq,PiLp.sub_apply,sub_sub_self]
  ring

lemma nearG_bound {ρ v : X → ℝ} {D : X → X →L[ℝ] ℝ}
    (i : Fin (d+1)) (hs : 0 ≤ σ) (hm : ∀ a, |ρ a| ≤ M)
    (hr : LipschitzWith R ρ) (hk : LipschitzWith K v)
    (hv : ∀ x, HasFDerivAt v (D x) x) (hD : LipschitzWith H D) (x y z : X) :
    |(gradientTerm i σ ρ v x (x-z) - farG i σ ρ v x (x-z)) -
     (gradientTerm i σ ρ v y (y-z) - farG i σ ρ v y (y-z))| ≤
      (((H:ℝ)*M + (K:ℝ)*R)*‖x-y‖) *
        (ball (0 : X) 1).indicator (fun z => ‖z‖ ^ (-σ)) z := by
  rw [nearG_eq,nearG_eq,← sub_mul,← mul_sub]
  by_cases hz : z ∈ ball (0 : X) 1
  · rw [indicator_of_mem hz]
    by_cases h0 : z = 0
    · have hM := (abs_nonneg _).trans (hm 0)
      subst z
      simp only [PiLp.zero_apply,zero_mul,abs_zero]
      positivity
    have hn := norm_pos_iff.mpr h0
    have hpow : (cap z ^ (σ+2))⁻¹ ≤ (‖z‖ ^ (σ+2))⁻¹ :=
      one_div_le_one_div_of_le (Real.rpow_pos_of_pos hn (σ+2))
        (Real.rpow_le_rpow (norm_nonneg z) (show ‖z‖ ≤ cap z from le_max_left _ _) (by linarith)) |>
        (fun h => by simpa only [one_div] using h)
    have hcap := cap_pos z
    have hinc : |v (y-z)-v y| ≤ (K:ℝ)*‖z‖ := by
      simpa only [sub_right_comm y z y, sub_self,zero_sub,norm_neg] using lip hk (y-z) y
    have hρ : |ρ (x-z)-ρ (y-z)| ≤ (R:ℝ)*‖x-y‖ := by
      simpa only [sub_sub_sub_cancel_right] using lip hr (x-z) (y-z)
    have hu := product_sub (increment hv hD x y z) (hm (x-z)) hinc hρ
    have he := origin_integrand_near_bound (σ:=σ) (density:=(1:ℝ)) (L:=(((H:ℝ)*M+(K:ℝ)*R)*‖x-y‖)) hn (coord z i)
      (hu.trans (le_of_eq (by ring)))
      (le_refl |(1:ℝ)|)
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hpow)]
    refine (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (abs_nonneg _)).trans ?_
    rw [mul_one,abs_one,mul_one,abs_div,abs_of_pos (Real.rpow_pos_of_pos hn (σ+2)),div_eq_mul_inv] at he
    exact he
  · rw [indicator_of_notMem hz,show cap z = ‖z‖ from max_eq_left (by simpa [mem_ball] using hz)]
    simp
end
end EAS.Second
#print axioms EAS.Second.nearG_bound


