import EASD.PhysicalAlignmentHigh
open MeasureTheory Filter Bornology
open scoped Topology
namespace EAS.HomogeneousInterpolation
noncomputable section
variable {n : ℕ} {σ : ℝ}

theorem distance_ratio (y : Point n) :
    Tendsto (fun x : Point n => ‖x-y‖ / ‖x‖) (cobounded _) (𝓝 1) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    ?_ (tendsto_const_nhds.div_atTop (a := ‖y‖) tendsto_norm_cobounded_atTop)
  filter_upwards [eventually_cobounded_le_norm (E := Point n) 1] with x hx
  have hp : 0 < ‖x‖ := by linarith
  rw [Real.norm_eq_abs, div_sub_one hp.ne', abs_div, abs_of_pos hp]
  exact div_le_div_of_nonneg_right (by simpa using abs_norm_sub_norm_le (x-y) x) hp.le

/-- Outside the support of the velocity, the leading coefficient is the
total momentum. The limit is independent of the direction at infinity. -/
theorem alignment_momentum_limit (hs : 0 < σ)
    {ρ : Point n → ℝ} {u : Point n → Point n} (hr : Continuous ρ)
    (hu : Continuous u) (hp : HasCompactSupport u) :
    Tendsto (fun x => ‖x‖ ^ σ • physicalAlignment σ ρ u x)
      (cobounded _) (𝓝 (∫ y, ρ y • u y)) := by
  obtain ⟨R,hR⟩ := isBounded_iff_forall_norm_le.mp hp.isCompact.isBounded
  have hrad (y) (hy : u y ≠ 0) : ‖y‖ ≤ R := hR y (subset_closure hy)
  let F := fun (x y : Point n) => (‖x-y‖ / ‖x‖) ^ (-σ) • (ρ y • u y)
  have he : (fun x => ∫ y, F x y) =ᶠ[cobounded _]
      (fun x => ‖x‖ ^ σ • physicalAlignment σ ρ u x) := by
    filter_upwards [eventually_cobounded_le_norm (E := Point n) (R+1)] with x hx
    have hz : u x = 0 := by by_contra hn; linarith [hrad x hn]
    unfold physicalAlignment
    rw [← integral_smul]
    apply integral_congr_ae
    filter_upwards with y
    simp only [F,alignmentIntegrand,hz,sub_zero,Real.div_rpow (norm_nonneg _) (norm_nonneg _),
      Real.rpow_neg (norm_nonneg x),div_inv_eq_mul,smul_smul]
    rw [mul_comm _ (‖x‖ ^ σ),mul_assoc]
  apply Tendsto.congr' he
  have hi : Integrable (fun y => ρ y • u y) volume :=
    (hr.smul hu).integrable_of_hasCompactSupport hp.smul_left
  apply tendsto_integral_filter_of_dominated_convergence
    (fun y => (1/2:ℝ)^(-σ) * ‖ρ y • u y‖) _ _ (hi.norm.const_mul _)
  · filter_upwards with y
    have h := (distance_ratio y).rpow_const (p := -σ) (Or.inl one_ne_zero)
    simpa [F] using h.smul (tendsto_const_nhds (x := ρ y • u y))
  · filter_upwards with x
    exact (((measurable_const.sub measurable_id).norm.div_const ‖x‖).pow_const (-σ)
      |>.smul (hr.measurable.smul hu.measurable)).aestronglyMeasurable
  · filter_upwards [eventually_cobounded_le_norm (E := Point n) (max 1 (2*R))] with x hx
    filter_upwards with y
    by_cases hz : u y = 0
    · simp [F,hz]
    have h := max_le_iff.mp hx
    have h1 : (1/2:ℝ) ≤ ‖x-y‖ / ‖x‖ := by
      apply (le_div_iff₀ (by linarith [h.1] : 0 < ‖x‖)).mpr
      linarith [h.2,hrad y hz,norm_le_norm_sub_add x y]
    unfold F; rw [norm_smul,Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos (by norm_num) h1
      (neg_nonpos.mpr hs.le)) (norm_nonneg _)
end
end EAS.HomogeneousInterpolation
#print axioms EAS.HomogeneousInterpolation.alignment_momentum_limit
