import EASD.FarKernelGraph
open MeasureTheory Metric Set SobolevSpace.Approximation PDE
open scoped Topology
namespace EAS.HomogeneousInterpolation
noncomputable section
variable {n : ℕ} {σ : ℝ}
open EAS.MixedSobolev
open scoped ENNReal
open SobolevSpace SobolevSpace.GraphSpace
open scoped Sobolev
variable {k : ℕ}

def farScalarConv (σ : ℝ) (f : Point n → ℝ) (x : Point n) :=
  ∫ y, smoothFar σ (x-y) * f y

theorem farScalarConv_bound (hs : 0 < σ) {f : Point n → ℝ} (hf : Integrable f) (x : Point n) :
    ‖farScalarConv σ f x‖ ≤ ∫ y, |f y| := by
  apply norm_integral_le_of_norm_le hf.abs
  apply Filter.Eventually.of_forall
  intro y
  rw [norm_mul,Real.norm_eq_abs, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (abs_nonneg _) (smoothFar_bound hs.le _)

theorem farScalarConv_measurable (σ : ℝ) {f : Point n → ℝ} (hf : Measurable f) :
    StronglyMeasurable (farScalarConv σ f) := by
  apply StronglyMeasurable.integral_prod_right
  exact (((far_smooth σ).continuous.measurable.comp
    (measurable_fst.sub measurable_snd)).mul (hf.comp measurable_snd)).stronglyMeasurable

theorem farScalarConv_test (hs : 0 < σ) {f : Point n → ℝ} (hf : Integrable f) (φ : Test n) :
    (∫ x, φ x * farScalarConv σ f x) = ∫ y, f y * ∫ x, φ x * smoothFar σ (x-y) := by
  let H := fun x y : Point n => φ x * f y * smoothFar σ (x-y)
  have hc : Continuous (fun p : Point n × Point n => smoothFar σ (p.1-p.2)) :=
    (far_smooth σ).continuous.comp (continuous_fst.sub continuous_snd)
  have hi : Integrable (Function.uncurry H) (volume.prod volume) :=
    ((φ.contDiff.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport).mul_prod hf).mul_bdd
      hc.aestronglyMeasurable (Filter.Eventually.of_forall fun p => smoothFar_bound hs.le (p.1-p.2))
  calc
    _ = ∫ x, ∫ y, H x y := by
      apply integral_congr_ae
      filter_upwards with x
      rw [farScalarConv, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with y
      unfold H
      ring
    _ = ∫ y, ∫ x, H x y := integral_integral_swap hi
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with y
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with x
      unfold H
      ring

theorem farGraphConv_ae [NeZero n] (hk : (n : ℝ) < 2 * k) (hs : 0 < σ)
    (K : VelocitySpace n k ℝ) (he : (K.val.1 : Point n → ℝ) =ᵐ[volume] smoothFar σ)
    {f : Point n → ℝ} (hf : Integrable f) (hm : Measurable f) :
    ((farGraphConv K f).val.1 : Point n → ℝ) =ᵐ[volume] farScalarConv σ f := by
  have hb : MemLp (farScalarConv σ f) ∞ volume :=
    memLp_top_of_bound (farScalarConv_measurable σ hm).aestronglyMeasurable _
      (Filter.Eventually.of_forall (farScalarConv_bound hs hf))
  apply ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp (farGraphConv K f).val.1).locallyIntegrable le_top) (hb.locallyIntegrable le_top)
  intro g hg hc
  let φ : Test n := ⟨g,hg,hc,Set.subset_univ _⟩
  have h := (farGraphConv_test hk K he hf φ).trans (farScalarConv_test hs hf φ).symm
  rw [testPairing_apply] at h
  exact h

end
end EAS.HomogeneousInterpolation
#print axioms EAS.HomogeneousInterpolation.farScalarConv_bound
#print axioms EAS.HomogeneousInterpolation.farScalarConv_measurable
#print axioms EAS.HomogeneousInterpolation.farScalarConv_test
#print axioms EAS.HomogeneousInterpolation.farGraphConv_ae
