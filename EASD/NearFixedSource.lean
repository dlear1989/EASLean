import EASD.NearSegmentIntegral
open MeasureTheory Metric Set SobolevSpace.Approximation PDE
open scoped Topology
namespace EAS.HomogeneousInterpolation
noncomputable section
variable {n : ℕ} {σ : ℝ}
open EAS.MixedSobolev
open scoped ENNReal

theorem near_segment_sum [NeZero n] (hs : 0 < σ) (hd : σ < n)
    {φ u : Point n → ℝ} (hφ : Continuous φ) (hu : ContDiff ℝ 1 u)
    {A B : ℝ} (ha : ∀ x, ‖φ x‖ ≤ A) (hb : ∀ i x, ‖axisD u i x‖ ≤ B)
    (y : Point n) (i : Fin n) :
    -(∫ z, axisD (smoothNear σ) i z * (φ (y+z) * (u y - u (y+z)))) =
      ∑ l : Fin n, nearPair (weightedPartial σ i l) φ (axisD u l) alongSegment y := by
  let G := fun (l : Fin n) (z : Point n) => weightedPartial σ i l z *
    (φ (y+z) * ∫ t, axisD u l ((y+z) + alongSegment (z,t)) ∂unitSeg)
  have he (l : Fin n) : Integrable (G l) ∧
      nearPair (weightedPartial σ i l) φ (axisD u l) alongSegment y = ∫ z, G l z :=
    nearPair_fubini (weightedPartial_integrable hs.le hd i l) hφ (axisD_cont hu l)
      alongSegment_cont ha (hb l) y
  have hh (l : Fin n) := (he l).2
  simp_rw [hh]
  rw [← integral_finsetSum _ (fun l _ => (he l).1), ← integral_neg]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro z
  have ht := velocity_segment hu (y+z) z
  rw [add_sub_cancel_right] at ht
  dsimp only
  rw [← mul_neg, ← mul_neg, neg_sub, ht, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  unfold G weightedPartial axisD alongSegment
  ring

set_option maxHeartbeats 600000 in
theorem near_fixed_source [NeZero n] (hs : 0 < σ) (hd : σ < n)
    {φ u : Point n → ℝ} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (hu : ContDiff ℝ 1 u)
    {A B C D : ℝ} (ha : ∀ x, ‖φ x‖ ≤ A) (hb : ∀ l x, ‖axisD u l x‖ ≤ B)
    (hv : ∀ x, ‖u x‖ ≤ C) (y : Point n) (i : Fin n) (hdφ : ∀ x, ‖axisD φ i x‖ ≤ D) :
    (∫ z, smoothNear σ z * (axisD φ i (y+z) * (u y - u (y+z)))) =
      (∑ l : Fin n, nearPair (weightedPartial σ i l) φ (axisD u l) alongSegment y) +
      nearPair (smoothNear σ) φ (axisD u i) (fun _ => 0) y := by
  have hi := (smoothNear_integrable hs.le hd).1
  have ht := nearPair_zero hi hφ.continuous (axisD_cont hu i) ha (hb i) y
  have hg (x : Point n) : ‖u y - u x‖ ≤ C+C :=
    (norm_sub_le _ _).trans (add_le_add (hv y) (hv x))
  have hl := (nearPair_zero hi (axisD_cont hφ i)
    (show Continuous (fun x => u y - u x) by fun_prop) hdφ hg y).1
  have he := near_increment_parts hs hd φ u hφ hc hu y (EuclideanSpace.single i 1)
  have hq (z : Point n) := near_product_rule hφ hu y z i
  simp only [axisD] at hq
  rw [ht.2, ← near_segment_sum hs hd hφ.continuous hu ha hb y i, ← sub_eq_iff_eq_add,
    ← integral_sub hl ht.1]
  simp only [axisD]
  simp_rw [hq] at he
  simpa only [mul_sub] using he

end
end EAS.HomogeneousInterpolation
#print axioms EAS.HomogeneousInterpolation.near_segment_sum
#print axioms EAS.HomogeneousInterpolation.near_fixed_source
