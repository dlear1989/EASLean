import EASD.DensityDivergenceData
import EASD.WeakTransportIdentity

open MeasureTheory SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal Sobolev

namespace EAS.HomogeneousInterpolation
noncomputable section

/-- The canonical bounded homogeneous graph of an actual density Hm element. -/
def densityHomogeneousClass {n m : ℕ} [NeZero n] (hm : (n : ℝ) < 2 * m)
    (R : W^{m,2}(ℝ^n)) : EAS.MixedSobolev.VelocitySpace n m ℝ :=
  densityHomogeneousGraph R (densityBoundedClass hm R) (densityBoundedClass_ae hm R)

/-- Sum of the actual weak gradient coordinate norms of an Hm scalar. -/
def densityGradientSize {n k : ℕ} [NeZero n] (hk : (n : ℝ) < 2 * k)
    (R : W^{k+1,2}(ℝ^n)) : ℝ :=
  ∑ i : Fin n, ‖homogeneousGradientBaseCLM hk i
    (densityHomogeneousClass (by push_cast; linarith : (n : ℝ) < 2 * (k + 1 : ℕ)) R)‖

/-- The top-order density commutator with an Hm coefficient has a genuine
L2 representative and the precise gradient/Hm tame structure. This applies
to the high-frequency coefficient H, whose Hm norm is controlled separately
by QuantitativeFrequencySplit. It does not assert the low-frequency estimate. -/
theorem high_density_commutator_estimate {n k : ℕ} [NeZero n] (hk0 : 0 < k)
    (hk : (n : ℝ) < 2 * k) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (R H : W^{k+1,2}(ℝ^n))
      (a : Fin (k + 1) → Fin n) (j : Fin n),
      ∃ W : Lp ℝ 2 (volume : Measure (Point n)),
        (∀ φ : EAS.MixedSobolev.Test n, EAS.MixedSobolev.testPairing 2 φ W =
          weakTransportTestCLM hk a j φ
            (densityHomogeneousClass (by push_cast; linarith) H)
            (densityHomogeneousClass (by push_cast; linarith) R)) ∧
        ‖W‖ ≤ C * (densityGradientSize hk H * ‖R‖ + densityGradientSize hk R * ‖H‖) := by
  obtain ⟨C, hC, hbound⟩ := weakTransportRemainder_bound (n := n) hk0 hk
  refine ⟨C, hC, fun R H a j => ?_⟩
  have hm : (n : ℝ) < 2 * (k + 1 : ℕ) := by push_cast; linarith
  let U := densityHomogeneousClass hm H
  let V := densityHomogeneousClass hm R
  have hgrad (T : W^{k+1,2}(ℝ^n)) (i : Fin n) :
      ‖homogeneousGradientBaseCLM hk i (densityHomogeneousClass hm T)‖ ≤ densityGradientSize hk T := by
    exact Finset.single_le_sum (s := Finset.univ) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
  have hnonneg (T : W^{k+1,2}(ℝ^n)) : 0 ≤ densityGradientSize hk T :=
    Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  refine ⟨weakTransportRemainder hk0 hk a j U V,
    fun φ => weakTransportRemainder_test hk0 hk a j U V φ, ?_⟩
  exact hbound U V (densityGradientSize hk H) (densityGradientSize hk R) ‖H‖ ‖R‖
    (hnonneg H) (hnonneg R) (norm_nonneg H) (norm_nonneg R)
    (densityHomogeneousGraph_top_bound H _ _) (densityHomogeneousGraph_top_bound R _ _)
    (hgrad H) a j (hgrad R j)

end
end EAS.HomogeneousInterpolation

#print axioms EAS.HomogeneousInterpolation.densityHomogeneousClass
#print axioms EAS.HomogeneousInterpolation.densityGradientSize
#print axioms EAS.HomogeneousInterpolation.high_density_commutator_estimate
