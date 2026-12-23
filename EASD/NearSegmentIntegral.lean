import EASD.NearSegment
open MeasureTheory Metric Set SobolevSpace.Approximation PDE
open scoped Topology
namespace EAS.HomogeneousInterpolation
noncomputable section
variable {n : ℕ} {σ : ℝ}
open EAS.MixedSobolev
open scoped ENNReal

def nearPair (w φ g : Point n → ℝ) (d : Point n × ℝ → Point n) (y : Point n) :=
  ∫ p, w p.1 * (φ (y+p.1) * g ((y+p.1)+d p)) ∂segmentVolume n

def alongSegment (p : Point n × ℝ) := -(p.2 • p.1)

theorem alongSegment_cont : Continuous (alongSegment (n := n)) := by
  unfold alongSegment
  fun_prop

theorem nearPair_fubini {w φ g : Point n → ℝ} {d : Point n × ℝ → Point n}
    (hw : Integrable w) (hc : Continuous φ) (hg : Continuous g) (hd : Continuous d)
    {A B : ℝ} (ha : ∀ x, ‖φ x‖ ≤ A) (hb : ∀ x, ‖g x‖ ≤ B) (y : Point n) :
    Integrable (fun z => w z * (φ (y+z) * ∫ t, g ((y+z)+d (z,t)) ∂unitSeg)) ∧
    nearPair w φ g d y = ∫ z, w z * (φ (y+z) * ∫ t, g ((y+z)+d (z,t)) ∂unitSeg) := by
  let G := fun p : Point n × ℝ => φ (y+p.1) * g ((y+p.1)+d p)
  have he : Continuous G := by unfold G; fun_prop
  have hn (p : Point n × ℝ) : ‖G p‖ ≤ A * B := by
    unfold G
    rw [norm_mul]
    exact mul_le_mul (ha _) (hb _) (norm_nonneg _) ((norm_nonneg _).trans (ha y))
  have hi : Integrable (fun p : Point n × ℝ => w p.1 * (φ (y+p.1) * g ((y+p.1)+d p)))
      (volume.prod ((volume : Measure ℝ).restrict (Icc 0 1))) :=
    (segment_average_bound w hw G he (A*B) hn).1
  constructor
  · simpa only [integral_const_mul, unitSeg] using hi.integral_prod_left
  · unfold nearPair segmentVolume unitSeg
    rw [integral_prod _ hi]
    simp only [integral_const_mul]

theorem nearPair_zero {w φ g : Point n → ℝ} (hw : Integrable w) (hc : Continuous φ)
    (hg : Continuous g) {A B : ℝ} (ha : ∀ x, ‖φ x‖ ≤ A) (hb : ∀ x, ‖g x‖ ≤ B) (y : Point n) :
    Integrable (fun z => w z * (φ (y+z) * g (y+z))) ∧
    nearPair w φ g (fun _ => 0) y = ∫ z, w z * (φ (y+z) * g (y+z)) := by
  simpa [unitSeg, integral_const, Measure.real] using nearPair_fubini hw hc hg
    (continuous_const (y := (0 : Point n))) ha hb y

end
end EAS.HomogeneousInterpolation
#print axioms EAS.HomogeneousInterpolation.alongSegment_cont
#print axioms EAS.HomogeneousInterpolation.nearPair_fubini
#print axioms EAS.HomogeneousInterpolation.nearPair_zero
