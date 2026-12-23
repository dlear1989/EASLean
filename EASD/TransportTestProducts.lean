import EASD.WeakTransportTerms
import EASD.MixedPairing

open MeasureTheory
open scoped ENNReal

namespace EAS.HomogeneousInterpolation
noncomputable section

/-- A tested Holder product is a continuous bilinear map, including the
LInfinity endpoint needed by a velocity which is not globally L2. -/
def testedProductCLM {n : ℕ} (p q r : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)] [ENNReal.HolderTriple p q r]
    (φ : EAS.MixedSobolev.Test n) :
    Lp ℝ p (volume : Measure (Point n)) →L[ℝ]
      Lp ℝ q (volume : Measure (Point n)) →L[ℝ] ℝ :=
  (ContinuousLinearMap.compL ℝ (Lp ℝ q (volume : Measure (Point n)))
    (Lp ℝ r (volume : Measure (Point n))) ℝ (EAS.MixedSobolev.testPairing r φ)).comp
      ((ContinuousLinearMap.mul ℝ ℝ).holderL volume p q r)

/-- The bundled bilinear pairing is exactly the product tested against φ. -/
theorem testedProductCLM_apply {n : ℕ} (p q r : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)] [ENNReal.HolderTriple p q r]
    (φ : EAS.MixedSobolev.Test n)
    (u : Lp ℝ p (volume : Measure (Point n))) (v : Lp ℝ q (volume : Measure (Point n))) :
    testedProductCLM p q r φ u v = ∫ x, φ x * (u x * v x) := by
  change EAS.MixedSobolev.testPairing r φ ((ContinuousLinearMap.mul ℝ ℝ).holder r u v) = _
  rw [EAS.MixedSobolev.testPairing_apply]
  apply integral_congr_ae
  filter_upwards [(ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := r) u v] with x hx
  change _ = u x * v x at hx
  simp only [smul_eq_mul, hx]

/-- Choice of almost-everywhere representatives does not change the tested product. -/
theorem testedProductCLM_apply_ae {n : ℕ} (p q r : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)] [ENNReal.HolderTriple p q r]
    (φ : EAS.MixedSobolev.Test n)
    (u : Lp ℝ p (volume : Measure (Point n))) (v : Lp ℝ q (volume : Measure (Point n)))
    (f g : Point n → ℝ) (hu : (u : Point n → ℝ) =ᵐ[volume] f)
    (hv : (v : Point n → ℝ) =ᵐ[volume] g) :
    testedProductCLM p q r φ u v = ∫ x, φ x * (f x * g x) := by
  rw [testedProductCLM_apply]
  apply integral_congr_ae
  filter_upwards [hu, hv] with x hx hy
  rw [hx, hy]

end
end EAS.HomogeneousInterpolation

#print axioms EAS.HomogeneousInterpolation.testedProductCLM_apply
#print axioms EAS.HomogeneousInterpolation.testedProductCLM_apply_ae
