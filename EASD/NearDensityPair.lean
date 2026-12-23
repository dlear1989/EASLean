import EASD.NearFixedSource
open MeasureTheory Metric Set SobolevSpace.Approximation PDE
open scoped Topology
namespace EAS.HomogeneousInterpolation
noncomputable section
variable {n : ℕ} {σ : ℝ}
open EAS.MixedSobolev
open scoped ENNReal

local instance segFinite : SFinite (segmentVolume n) := by
  unfold segmentVolume
  infer_instance

def shiftedPair (ρ w φ g : Point n → ℝ) (d : Point n × ℝ → Point n) :=
  ∫ p, w p.1 * (∫ x, φ x * (g (x+d p) * ρ (x + -p.1))) ∂segmentVolume n

set_option maxHeartbeats 600000 in
theorem density_nearPair {ρ w φ g : Point n → ℝ} {d : Point n × ℝ → Point n}
    (hr : Integrable ρ) (hw : Integrable w) (hc : Continuous φ) (hg : Continuous g)
    (hd : Continuous d) {A B : ℝ} (ha : ∀ x, ‖φ x‖ ≤ A) (hb : ∀ x, ‖g x‖ ≤ B) :
    Integrable (fun y => ρ y * nearPair w φ g d y) ∧
    (∫ y, ρ y * nearPair w φ g d y) = shiftedPair ρ w φ g d := by
  let G := fun (y : Point n) (p : Point n × ℝ) => φ (y+p.1) * g ((y+p.1)+d p)
  have he : Continuous (Function.uncurry G) := by unfold G Function.uncurry; fun_prop
  have hn (y : Point n) (p : Point n × ℝ) : ‖G y p‖ ≤ A * B := by
    unfold G
    rw [norm_mul]
    exact mul_le_mul (ha _) (hb _) (norm_nonneg _) ((norm_nonneg _).trans (ha y))
  have h1 : Integrable (fun _ : ℝ => (1:ℝ)) unitSeg := continuousOn_const.integrableOn_Icc
  have hw' : Integrable (fun p : Point n × ℝ => w p.1) (segmentVolume n) := by
    simpa only [mul_one, segmentVolume, unitSeg] using hw.mul_prod h1
  let H := fun (y : Point n) (p : Point n × ℝ) => ρ y * w p.1 * G y p
  have hi : Integrable (Function.uncurry H) (volume.prod (segmentVolume n)) :=
    (hr.mul_prod hw').mul_bdd he.aestronglyMeasurable
      (Filter.Eventually.of_forall fun q => hn q.1 q.2)
  have hl (y : Point n) : ρ y * nearPair w φ g d y = ∫ p, H y p ∂segmentVolume n := by
    unfold nearPair H G
    simp only [mul_assoc, integral_const_mul]
  simp_rw [hl]
  refine ⟨hi.integral_prod_left, ?_⟩
  unfold shiftedPair
  rw [integral_integral_swap hi]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro p
  dsimp only [H, G]
  rw [← integral_add_right_eq_self (fun x => φ x * (g (x+d p) * ρ (x + -p.1))) p.1,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  simp only [add_neg_cancel_right]
  ring

end
end EAS.HomogeneousInterpolation
#print axioms EAS.HomogeneousInterpolation.density_nearPair
