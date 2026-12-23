import EASD.RegularizedDensityTemporal
import EASD.DensityCommutatorEnergy
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

open MeasureTheory SobolevSpace EAS.MixedSobolev EAS.DataApproximation
open EAS.HomogeneousInterpolation
open scoped ENNReal Sobolev

namespace EAS.HomogeneousEmbedding
noncomputable section

/-- The actual differentiated density source: minus the commutator and
minus the derivative of rho div u, both in the same L2 space. -/
def densityRowSource {n m : ℕ} (W : JetIndex n m → Lp ℝ 2 (volume : Measure (Point n)))
    (Q : W^{m,2}(ℝ^n)) (a : JetIndex n m) : Lp ℝ 2 (volume : Measure (Point n)) :=
  -(W a + sobolevWordVolumeCLM (jetWord a) Q)

theorem densityRowSource_test {n m : ℕ} (W : JetIndex n m → Lp ℝ 2 (volume : Measure (Point n)))
    (Q : W^{m,2}(ℝ^n)) (a : JetIndex n m) (φ : Test n) :
    testPairing 2 φ (densityRowSource W Q a) =
      -testPairing 2 φ (W a) - testPairing 2 φ (sobolevWordVolumeCLM (jetWord a) Q) := by
  simp only [densityRowSource, map_neg, map_add]
  ring

/-- The complete source sum is bounded by the two spatial estimates already
verified, with no derivative of the commutator or extra derivative of rho. -/
theorem densityRowSource_sum_bound {n m : ℕ}
    (W : JetIndex n m → Lp ℝ 2 (volume : Measure (Point n))) (Q : W^{m,2}(ℝ^n)) :
    (∑ a : JetIndex n m, ‖densityRowSource W Q a‖) ≤
      (∑ a : JetIndex n m, ‖W a‖) + (Fintype.card (JetIndex n m) : ℝ) * ‖Q‖ := by
  have hq (a : JetIndex n m) : ‖sobolevWordVolumeCLM (jetWord a) Q‖ ≤ ‖Q‖ := by
    change ‖wholeSpaceRowCLM 2 (SobolevSpace.GraphSpace.wordCoordinateCLM m (jetWord a) Q)‖ ≤ _
    exact (Lp.compMeasurePreservingₗᵢ ℝ id _).norm_map _ |>.le.trans
      (SobolevSpace.GraphSpace.norm_wordCoordinateCLM_le _ Q)
  calc
    _ ≤ ∑ a : JetIndex n m, (‖W a‖ + ‖Q‖) := Finset.sum_le_sum (fun a _ => by
      simpa only [densityRowSource, norm_neg] using
        (norm_add_le (W a) (sobolevWordVolumeCLM (jetWord a) Q)).trans (add_le_add le_rfl (hq a)))
    _ = _ := by simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Equality against all compact smooth tests identifies actual L2 classes.
This converts differentiated distributional equations into the L2 equations
required by the temporal energy theorem. -/
theorem density_L2_eq_of_test {n : ℕ} (u v : Lp ℝ 2 (volume : Measure (Point n)))
    (h : ∀ φ : Test n, testPairing 2 φ u = testPairing 2 φ v) : u = v := by
  apply Lp.ext
  apply ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp u).locallyIntegrable (by norm_num)) ((Lp.memLp v).locallyIntegrable (by norm_num))
  intro f hf hc
  let φ : Test n := ⟨f, hf, hc, Set.subset_univ _⟩
  simpa only [testPairing_apply, φ, TestFunction.coe_mk] using h φ

/-- The differentiated weak equation, with the verified commutator and
product source, determines the actual L2 evolution equation. -/
theorem density_row_equation_of_tests {n m : ℕ}
    (W : JetIndex n m → Lp ℝ 2 (volume : Measure (Point n))) (Q : W^{m,2}(ℝ^n))
    (a : JetIndex n m) (V T D : Lp ℝ 2 (volume : Measure (Point n))) (ε : ℝ)
    (h : ∀ φ : Test n, testPairing 2 φ V = -testPairing 2 φ T + ε * testPairing 2 φ D -
      testPairing 2 φ (W a) - testPairing 2 φ (sobolevWordVolumeCLM (jetWord a) Q)) :
    V = -T + ε • D + densityRowSource W Q a := by
  apply density_L2_eq_of_test
  intro φ
  rw [map_add, map_add, map_neg, map_smul, densityRowSource_test]
  simp only [smul_eq_mul]
  linarith only [h φ]

end
end EAS.HomogeneousEmbedding

#print axioms EAS.HomogeneousEmbedding.densityRowSource_test
#print axioms EAS.HomogeneousEmbedding.densityRowSource_sum_bound
#print axioms EAS.HomogeneousEmbedding.density_L2_eq_of_test

#print axioms EAS.HomogeneousEmbedding.density_row_equation_of_tests
