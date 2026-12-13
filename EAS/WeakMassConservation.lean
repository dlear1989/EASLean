import EAS.OriginWeakDensity

namespace EAS.WeakMassConservation

open MeasureTheory Set Filter Metric
open scoped NNReal Topology ContDiff

/-- Conservation of total density from the genuine tested continuity
equation and bounded velocity. No flow Jacobian or moment assumption is
needed: compact cutoffs tend to one and their flux errors vanish. -/
theorem mass {d : ℕ} {t U N : ℝ}
    (ρ : ℝ → OriginSpace d → ℝ) (u : ℝ → OriginSpace d → OriginSpace d)
    (ht : 0 ≤ t) (hρ : ∀ s ∈ Icc 0 t, Integrable (ρ s))
    (hU : ∀ s ∈ Icc 0 t, ∀ x, ‖u s x‖ ≤ U)
    (hN : ∀ s ∈ Icc 0 t, (∫ x, |ρ s x|) ≤ N)
    (hweak : EAS.OriginWeakDensity.TestedContinuity t ρ u) :
    (∫ x, ρ t x) = ∫ x, ρ 0 x := by
  obtain ⟨C, hC, hprofile⟩ := EAS.AlignmentCutoffs.profile_derivative_bound d
  let r : ℕ → ℝ := fun k => (k : ℝ) + 1
  have hr (k : ℕ) : 0 < r k := by dsimp only [r]; positivity
  let ψ : ℕ → OriginSpace d → ℝ := fun k => EAS.originBump (OriginSpace d) (hr k)
  have hψeq (k : ℕ) : ψ k = fun x => 1 - EAS.AlignmentCutoffs.cutoff (r k) x := by
    funext x
    rw [EAS.OriginDensityCutoffs.cutoff_eq (hr k)]
    dsimp only [ψ]
    ring
  have hψD (k : ℕ) (x : OriginSpace d) :
      fderiv ℝ (ψ k) x = -EAS.AlignmentCutoffs.cutoffDeriv (r k) x := by
    rw [hψeq]
    have h := (hasFDerivAt_const (1 : ℝ) x).sub (EAS.AlignmentCutoffs.cutoff_hasFDerivAt (r k) x)
    change HasFDerivAt (fun y => 1 - EAS.AlignmentCutoffs.cutoff (r k) y) _ x at h
    simpa only [zero_sub] using h.fderiv
  have hD (k : ℕ) (x : OriginSpace d) : ‖fderiv ℝ (ψ k) x‖ ≤ C / r k := by
    rw [hψD, norm_neg]
    exact EAS.AlignmentCutoffs.cutoffDeriv_norm_le (hr k) hprofile x
  have hU0 : 0 ≤ U := (norm_nonneg _).trans (hU 0 ⟨le_rfl, ht⟩ 0)
  have hN0 : 0 ≤ N := (integral_nonneg (fun x => abs_nonneg (ρ 0 x))).trans (hN 0 ⟨le_rfl, ht⟩)
  have hflux (k : ℕ) (s : ℝ) (hs : s ∈ Icc 0 t) :
      |∫ x, fderiv ℝ (ψ k) x (u s x) * ρ s x| ≤ (C / r k * U) * N := by
    have hb (x : OriginSpace d) : ‖fderiv ℝ (ψ k) x (u s x) * ρ s x‖ ≤ (C / r k * U) * |ρ s x| := by
      have hd := ((fderiv ℝ (ψ k) x).le_opNorm (u s x)).trans
        (mul_le_mul (hD k x) (hU s hs x) (norm_nonneg _) (by positivity))
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right hd (abs_nonneg _)
    have h := norm_integral_le_of_norm_le ((hρ s hs).abs.const_mul (C / r k * U))
      (Filter.Eventually.of_forall hb)
    rw [integral_const_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_left (hN s hs) (by positivity))
  have hbound (k : ℕ) : |(∫ x, ψ k x * ρ t x) - (∫ x, ψ k x * ρ 0 x)| ≤
      (t * C * U * N) * (1 / ((k : ℝ) + 1)) := by
    rw [hweak (ψ k) (EAS.originBump (OriginSpace d) (hr k)).contDiff
      (EAS.originBump (OriginSpace d) (hr k)).hasCompactSupport]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t)
      (f := fun s => ∫ x, fderiv ℝ (ψ k) x (u s x) * ρ s x)
      (C := (C / r k * U) * N) (by
        intro s hs
        rw [uIoc_of_le ht] at hs
        simpa only [Real.norm_eq_abs] using hflux k s ⟨hs.1.le, hs.2⟩)
    simp only [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht] at h
    exact h.trans_eq (by dsimp only [r]; ring)
  have hrTop : Tendsto r atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have hψlim (x : OriginSpace d) : ∀ᶠ k in atTop, ψ k x = 1 := by
    filter_upwards [hrTop.eventually (eventually_ge_atTop ‖x‖)] with k hk
    exact EAS.originBump_inside (hr k) hk
  have hlimit (s : ℝ) (hs : s ∈ Icc 0 t) :
      Tendsto (fun k => ∫ x, ψ k x * ρ s x) atTop (𝓝 (∫ x, ρ s x)) := by
    apply EAS.integral_cutoff_limit (hρ s hs)
    · intro k
      exact (show ContDiff ℝ 1 (EAS.originBump (OriginSpace d) (hr k)) from
        (EAS.originBump (OriginSpace d) (hr k)).contDiff).continuous.measurable
    · intro k x
      rw [abs_of_nonneg (EAS.originBump (OriginSpace d) (hr k)).nonneg]
      exact (EAS.originBump (OriginSpace d) (hr k)).le_one
    · filter_upwards with x
      exact fun _ => hψlim x
  have hlim0 : Tendsto (fun k => |(∫ x, ψ k x * ρ t x) - (∫ x, ψ k x * ρ 0 x)|) atTop (𝓝 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (t * C * U * N)
    simp only [mul_zero] at h
    exact squeeze_zero (fun _ => abs_nonneg _) hbound h
  have hlim := ((hlimit t ⟨ht, le_rfl⟩).sub (hlimit 0 ⟨le_rfl, ht⟩)).norm
  simp only [Real.norm_eq_abs] at hlim
  exact sub_eq_zero.mp (abs_eq_zero.mp (tendsto_nhds_unique hlim hlim0))

end EAS.WeakMassConservation

#print axioms EAS.WeakMassConservation.mass
