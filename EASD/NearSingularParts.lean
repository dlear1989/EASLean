import EASD.NearTruncation
open MeasureTheory Metric Set SobolevSpace.Approximation PDE
open scoped Topology
namespace EAS.HomogeneousInterpolation
noncomputable section
variable {n : ℕ} {σ : ℝ}

open Filter
set_option maxHeartbeats 800000 in
theorem near_singular_parts [NeZero n] (hs : 0 < σ) (hd : σ < n)
    (g : Point n → ℝ) (hg : ContDiff ℝ 1 g) (v : Point n)
    {M : ℝ} (hm : 0 ≤ M) (h0 : ∀ z, ‖g z‖ ≤ ‖z‖ * M)
    (h1 : ∀ z, ‖fderiv ℝ g z v‖ ≤ M) :
    (∫ z, smoothNear σ z * fderiv ℝ g z v) =
      -∫ z, fderiv ℝ (smoothNear σ) z v * g z := by
  obtain ⟨B,hB,hb⟩ := cutNear_weighted (n := n) σ
  obtain ⟨hi,hj⟩ := smoothNear_integrable hs.le hd
  let r := fun k : ℕ => 1 / ((k:ℝ)+1)
  have hr (k : ℕ) : 0 < r k := by unfold r; positivity
  have ht : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have he : ∀ᵐ z : Point n ∂volume, ∀ᶠ k in atTop,
      cutNear σ (r k) =ᶠ[𝓝 z] smoothNear σ := by
    filter_upwards [show ∀ᵐ z : Point n ∂volume, z ≠ 0 from by simp [ae_iff]] with z hz
    have hh := ht.eventually (gt_mem_nhds (half_pos (norm_pos_iff.mpr hz)))
    filter_upwards [hh] with k hk
    exact cutNear_eventually σ (hr k) (by linarith)
  have hl : Tendsto (fun k => ∫ z, cutNear σ (r k) z * fderiv ℝ g z v) atTop
      (𝓝 (∫ z, smoothNear σ z * fderiv ℝ g z v)) := by
    apply tendsto_integral_of_dominated_convergence (fun z => ‖smoothNear σ z‖ * M)
    · intro k
      exact ((cutNear_smooth σ (hr k)).continuous.mul
        ((hg.continuous_fderiv one_ne_zero).clm_apply continuous_const)).aestronglyMeasurable
    · exact hi.norm.mul_const M
    · intro k
      apply Eventually.of_forall
      intro z
      rw [norm_mul]
      exact mul_le_mul (cutNear_bound _ _ _) (h1 z) (norm_nonneg _) (norm_nonneg _)
    · filter_upwards [he] with z hz
      apply tendsto_const_nhds.congr'
      filter_upwards [hz] with k hk
      rw [hk.eq_of_nhds]
  have hu : Tendsto (fun k => ∫ z, fderiv ℝ (cutNear σ (r k)) z v * g z) atTop
      (𝓝 (∫ z, fderiv ℝ (smoothNear σ) z v * g z)) := by
    apply tendsto_integral_of_dominated_convergence (fun z =>
      (‖z‖ * ‖fderiv ℝ (smoothNear σ) z‖ + B * ‖smoothNear σ z‖) * (‖v‖ * M))
    · intro k
      exact ((((cutNear_smooth σ (hr k)).continuous_fderiv one_ne_zero).clm_apply
        continuous_const).mul hg.continuous).aestronglyMeasurable
    · exact (hj.add (hi.norm.const_mul B)).mul_const _
    · intro k
      apply Eventually.of_forall
      intro z
      rw [norm_mul]
      apply (mul_le_mul ((fderiv ℝ (cutNear σ (r k)) z).le_opNorm v) (h0 z)
        (norm_nonneg _) (by positivity)).trans
      apply le_trans _ (mul_le_mul_of_nonneg_right (hb _ (hr k) z) (by positivity))
      exact le_of_eq (by ring)
    · filter_upwards [he] with z hz
      apply tendsto_const_nhds.congr'
      filter_upwards [hz] with k hk
      rw [hk.fderiv_eq]
  exact tendsto_nhds_unique hl (hu.neg.congr' (Eventually.of_forall fun k =>
    (PDE.Analysis.integral_mul_fderiv_eq_neg v (cutNear_smooth σ (hr k)) hg
      (cutNear_compact σ (r k))).symm))

end
end EAS.HomogeneousInterpolation
#print axioms EAS.HomogeneousInterpolation.near_singular_parts
