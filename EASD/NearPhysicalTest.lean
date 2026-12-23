import EASD.NearDensityPair
open MeasureTheory Metric Set SobolevSpace.Approximation PDE
open scoped Topology
namespace EAS.HomogeneousInterpolation
noncomputable section
variable {n : ℕ} {σ : ℝ}
open EAS.MixedSobolev
open scoped ENNReal

def nearScalar (σ : ℝ) (ρ u : Point n → ℝ) (x : Point n) :=
  ∫ y, (smoothNear σ (x-y) * ρ y) * (u y - u x)

theorem density_force_test {ρ u ψ : Point n → ℝ}
    (hr : Integrable ρ) (hw : Integrable (smoothNear (n := n) σ))
    (hc : Continuous ψ) (hu : Continuous u)
    {A B : ℝ} (ha : ∀ x, ‖ψ x‖ ≤ A) (hb : ∀ x, ‖u x‖ ≤ B) :
    (∫ x, ψ x * nearScalar σ ρ u x) =
    ∫ y, ρ y * ∫ z, smoothNear σ z * (ψ (y+z) * (u y - u (y+z))) := by
  let G := fun p : Point n × Point n => ψ p.2 * (u p.1 - u p.2)
  have hg : Continuous G := by unfold G; fun_prop
  have hn (p : Point n × Point n) : ‖G p‖ ≤ A * (B+B) := by
    unfold G
    rw [norm_mul]
    exact mul_le_mul (ha _) ((norm_sub_le _ _).trans (add_le_add (hb _) (hb _)))
      (norm_nonneg _) ((norm_nonneg _).trans (ha p.2))
  have hi := (measurePreserving_prod_neg_add volume volume).integrable_comp_of_integrable (hr.mul_prod hw)
  let H := fun y x : Point n => ρ y * smoothNear σ (-y+x) * G (y,x)
  have hH : Integrable (Function.uncurry H) (volume.prod volume) :=
    hi.mul_bdd hg.aestronglyMeasurable (Filter.Eventually.of_forall hn)
  calc
    _ = ∫ x, ∫ y, H y x := by
      apply integral_congr_ae
      filter_upwards with x
      unfold nearScalar
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with y
      simp only [H,G,sub_eq_neg_add]
      ring
    _ = ∫ y, ∫ x, H y x := (integral_integral_swap hH).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with y
      rw [← integral_add_left_eq_self (H y) y, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with z
      simp only [H,G,neg_add_cancel_left,mul_assoc]

set_option maxHeartbeats 600000 in
theorem physical_near_test [NeZero n] (hs : 0 < σ) (hd : σ < n)
    {ρ φ u : Point n → ℝ} (hr : Integrable ρ) (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ)
    (hu : ContDiff ℝ 1 u) {A B C D : ℝ} (ha : ∀ x, ‖φ x‖ ≤ A)
    (hb : ∀ l x, ‖axisD u l x‖ ≤ B) (hv : ∀ x, ‖u x‖ ≤ C)
    (i : Fin n) (hdφ : ∀ x, ‖axisD φ i x‖ ≤ D) :
    (∫ x, axisD φ i x * nearScalar σ ρ u x) =
      (∑ l : Fin n, shiftedPair ρ (weightedPartial σ i l) φ (axisD u l) alongSegment) +
        shiftedPair ρ (smoothNear σ) φ (axisD u i) (fun _ => 0) := by
  have hw := (smoothNear_integrable hs.le hd).1
  have h (l : Fin n) := density_nearPair hr (weightedPartial_integrable hs.le hd i l)
    hφ.continuous (axisD_cont hu l) alongSegment_cont ha (hb l)
  have hz := density_nearPair hr hw hφ.continuous (axisD_cont hu i)
    (continuous_const (y := (0 : Point n))) ha (hb i)
  rw [density_force_test hr hw (axisD_cont hφ i) hu.continuous hdφ hv, ← hz.2]
  have he (l : Fin n) := (h l).2
  simp_rw [← he]
  rw [← integral_finsetSum _ (fun l _ => (h l).1),
    ← integral_add (integrable_finsetSum _ (fun l _ => (h l).1)) hz.1]
  apply integral_congr_ae
  filter_upwards with y

  rw [near_fixed_source hs hd hφ hc hu ha hb hv y i hdφ, mul_add, Finset.mul_sum]

end
end EAS.HomogeneousInterpolation
#print axioms EAS.HomogeneousInterpolation.density_force_test
#print axioms EAS.HomogeneousInterpolation.physical_near_test
