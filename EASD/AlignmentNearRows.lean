import EASD.AlignmentAverage

open MeasureTheory EAS.MixedSobolev SobolevSpace.Approximation SobolevSpace
open scoped ENNReal Sobolev
namespace EAS.HomogeneousInterpolation
noncomputable section
variable {n k : ℕ} [NeZero n] (hk0 : 0 < k) (hk : (n : ℝ) < 2 * k)


def weightedPartial (σ : ℝ) (i l : Fin n) (z : Point n) : ℝ :=
  z l * fderiv ℝ (smoothNear σ) z (EuclideanSpace.single i 1)

theorem weightedPartial_integrable {σ : ℝ} (hs : 0 ≤ σ) (hd : σ < n)
    (i l : Fin n) : Integrable (weightedPartial σ i l) := by
  apply (smoothNear_integrable hs hd).2.mono'
  · exact ((EuclideanSpace.proj l : Point n →L[ℝ] ℝ).continuous.measurable.mul
      (measurable_fderiv_apply_const ℝ (smoothNear σ) (EuclideanSpace.single i 1))).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro z
  rw [weightedPartial, norm_mul]
  have hb := (fderiv ℝ (smoothNear σ) z).le_opNorm (EuclideanSpace.single i 1)
  simp at hb
  exact mul_le_mul (PiLp.norm_apply_le z l) hb (norm_nonneg _) (norm_nonneg _)

def nearAverage (U : VelocitySpace n (k+1) (Point n)) (R : W^{k,2}(ℝ^n))
    (i j : Fin n) (a : Fin k → Fin n) (w : Point n → ℝ) (y : Point n × ℝ → Point n) :=
  ∫ p, w p.1 • nearTopProduct hk0 hk U R i j a y p ∂segmentVolume n

theorem nearAverage_bound :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (U : VelocitySpace n (k+1) (Point n)) (R : W^{k,2}(ℝ^n))
      (i j : Fin n) (a : Fin k → Fin n) (w : Point n → ℝ) (y : Point n × ℝ → Point n),
      Integrable w → Continuous y →
      Integrable (fun p => w p.1 • nearTopProduct hk0 hk U R i j a y p) (segmentVolume n) ∧
      ‖nearAverage hk0 hk U R i j a w y‖ ≤ (∫ z, |w z|) * (C * nearDataRate hk U R) := by
  obtain ⟨C,hC,hb⟩ := shiftedGradientDensity_bound hk0 hk
  exact ⟨C,hC,fun U R i j a w y hw hy =>
    segment_average_bound w hw _ (nearTopProduct_continuous hk0 hk U R i j a hy) _
      (fun p => hb U R i j (y p) (-p.1) a)⟩

/-- Candidate order k+1 row for the near force, component j and direction i.
The sign is from u(x-z)-u(x) and from differentiation of -u(x). -/
def nearForceRow (σ : ℝ) (U : VelocitySpace n (k+1) (Point n)) (R : W^{k,2}(ℝ^n))
    (i j : Fin n) (a : Fin k → Fin n) :=
  -(∑ l : Fin n, nearAverage hk0 hk U R l j a (weightedPartial σ i l) (fun p => -(p.2 • p.1))) -
    nearAverage hk0 hk U R i j a (smoothNear σ) (fun _ => 0)

def nearConstant (σ : ℝ) (i : Fin n) :=
  (∑ l : Fin n, ∫ z, |weightedPartial σ i l z|) + ∫ z : Point n, |smoothNear σ z|

theorem nearForceRow_bound {σ : ℝ} (hs : 0 ≤ σ) (hd : σ < n) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (U : VelocitySpace n (k+1) (Point n)) (R : W^{k,2}(ℝ^n))
      (i j : Fin n) (a : Fin k → Fin n),
      ‖nearForceRow hk0 hk σ U R i j a‖ ≤ nearConstant σ i * (C * nearDataRate hk U R) := by
  obtain ⟨C,hC,hb⟩ := nearAverage_bound hk0 hk
  refine ⟨C,hC,fun U R i j a => ?_⟩
  unfold nearForceRow nearConstant
  apply (norm_sub_le _ _).trans
  rw [norm_neg, add_mul, Finset.sum_mul]
  apply add_le_add
  · apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro l _
    exact (hb U R l j a _ _ (weightedPartial_integrable hs hd i l)
      (continuous_snd.smul continuous_fst).neg).2
  · exact (hb U R i j a _ _ (smoothNear_integrable hs hd).1 continuous_const).2

end
end EAS.HomogeneousInterpolation
#print axioms EAS.HomogeneousInterpolation.weightedPartial_integrable
#print axioms EAS.HomogeneousInterpolation.nearAverage_bound
#print axioms EAS.HomogeneousInterpolation.nearForceRow_bound
