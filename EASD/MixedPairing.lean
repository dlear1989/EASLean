import PDE.Spaces.Sobolev.GraphSpace.Topology.Completeness
import PDE.Spaces.Sobolev.Foundations.VectorValued.WeakDerivatives

open MeasureTheory TopologicalSpace
open scoped ENNReal Distributions

namespace EAS.MixedSobolev

noncomputable section

abbrev Point (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Test (n : ℕ) := 𝓓((⊤ : Opens (Point n)), ℝ)

/-- The same compactly supported smooth test belongs to every dual exponent. -/
def testLp {n : ℕ} (p : ℝ≥0∞) (φ : Test n) :
    Lp ℝ (ENNReal.conjExponent p) (volume : Measure (Point n)) :=
  (φ.contDiff.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport).toLp φ

/-- Pair a vector-valued Lp class with a real test, with no global L2 requirement. -/
def testPairing {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (φ : Test n) :
    Lp F p (volume : Measure (Point n)) →L[ℝ] F :=
  (ContinuousLinearMap.lpPairing volume p (ENNReal.conjExponent p)
    (ContinuousLinearMap.lsmul ℝ ℝ).flip).flip (testLp p φ)

/-- The bundled pairing is exactly the distributional test integral. -/
theorem testPairing_apply {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (φ : Test n)
    (f : Lp F p (volume : Measure (Point n))) :
    testPairing p φ f = ∫ x, φ x • f x := by
  have hae : (testLp p φ : Point n → ℝ) =ᵐ[volume] φ :=
    (φ.contDiff.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport).coeFn_toLp
  rw [testPairing, ContinuousLinearMap.flip_apply]
  rw [ContinuousLinearMap.lpPairing_eq_integral]
  apply integral_congr_ae
  filter_upwards [hae] with x hx
  simp [hx]

/-- Dual test class for another locally finite measure on the same Euclidean space. -/
def testLpOn {n : ℕ} (p : ℝ≥0∞) (ν : Measure (Point n)) [IsFiniteMeasureOnCompacts ν]
    (φ : Test n) : Lp ℝ (ENNReal.conjExponent p) ν :=
  (φ.contDiff.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport).toLp φ

/-- The pairing with domain measure, used for the density Sobolev quotient spaces. -/
def testPairingOn {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (ν : Measure (Point n)) [IsFiniteMeasureOnCompacts ν]
    (φ : Test n) : Lp F p ν →L[ℝ] F :=
  (ContinuousLinearMap.lpPairing ν p (ENNReal.conjExponent p)
    (ContinuousLinearMap.lsmul ℝ ℝ).flip).flip (testLpOn p ν φ)

/-- The domain-measure pairing has the expected Bochner integral. -/
theorem testPairingOn_apply {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (ν : Measure (Point n)) [IsFiniteMeasureOnCompacts ν]
    (φ : Test n) (f : Lp F p ν) :
    testPairingOn p ν φ f = ∫ x, φ x • f x ∂ν := by
  have hae : (testLpOn p ν φ : Point n → ℝ) =ᵐ[ν] φ :=
    (φ.contDiff.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport).coeFn_toLp
  rw [testPairingOn, ContinuousLinearMap.flip_apply, ContinuousLinearMap.lpPairing_eq_integral]
  apply integral_congr_ae
  filter_upwards [hae] with x hx
  simp [hx]

end
end EAS.MixedSobolev
