import EASD.StrongAdjoint
import EASD.MildDerivativePath
import EASD.NearRepresentatives
open SobolevSpace.Approximation Filter
open PDE HeatEquation.WholeSpace
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace EAS.MixedSobolev EAS.DataApproximation
open EAS.HomogeneousEmbedding EAS.HomogeneousInterpolation EAS.UniformTime
local notation "Pt" => EAS.MixedSobolev.Point
open scoped ENNReal Sobolev Topology
namespace EAS.Mild
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1100000
variable {n k m : ℕ} {t : ℝ}
open scoped Convolution


open SobolevSpace.VectorValued
variable (μ : Mollifier n) {ε : ℝ} (he : 0 < ε)

open PDE.Analysis
theorem rowTest_volume (φ : Test n) (u : Row2 n) :
    rowTest φ u = testPairing 2 φ (wholeSpaceL2Equiv u) :=
  congrArg (testPairing 2 φ) (Lp.ext ((toVolume_ae _).trans (wholeSpaceL2Equiv_ae u).symm))

theorem rowTest_smooth (φ : Test n) (u : Row2 n) :
    rowTest φ (mollifierRowCLM μ he u) = rowTest (adjTest μ he φ) u := by
  rw [rowTest_volume,rowTest_volume,wholeSpaceL2Equiv_mollifierRowCLM,
    testPairing_apply,testPairing_apply]
  refine Eq.trans ?_ (adjTest_pair μ he φ (wholeSpaceL2Equiv u))
  exact integral_congr_ae ((convolutionL2CLM_ae_eq (scaled μ ε) (integrable_scaled μ he)
    (wholeSpaceL2Equiv u)).mono fun x hx => congrArg (φ x • ·) hx)

theorem rowTest_word (φ : Test n) (V : W^{m,2}(ℝ^n)) (α : List (Fin n)) (ha : α.length ≤ m) :
    testPairing 2 φ (sobolevWordVolumeCLM α V) =
      rowTest φ (V.val (derivIndexOfList α ha)) := by
  apply congrArg (testPairing 2 φ)
  apply Lp.ext
  apply EventuallyEq.trans _ (toVolume_ae _).symm
  simpa only [sobolevWordVolumeCLM, ContinuousLinearMap.comp_apply, wordCoordinateCLM_of_le α ha,
    wkpCoordinateCLM_apply] using wholeSpaceRowCLM_ae 2 (wordCoordinateCLM m α V)

theorem rowTest_deriv (φ : Test n) (u : Row2 n) (j : Fin n) :
    rowTest φ (mollifierDerivativeRowCLM μ he j u) =
      -rowTest (iteratedPartialDerivTest [j] (adjTest μ he φ)) u := by
  let V := mollifierH1CLM μ he u
  have hh := sobolev_word_test_identity V [j] le_rfl φ
  rw [rowTest_word _ _ [] (by simp),rowTest_word _ _ [j] le_rfl,
    derivIndexOfList_nil] at hh
  have hb : V.val (baseIndex n 1) = mollifierRowCLM μ he u := mollifierH1CLM_base μ he u
  have hd : V.val (derivIndexOfList [j] le_rfl) = mollifierDerivativeRowCLM μ he j u :=
    mollifierH1CLM_derivative μ he u j
  rw [hb,hd,rowTest_smooth,← adjTest_deriv] at hh
  simp only [List.length_singleton,pow_one,neg_one_mul] at hh
  rw [hh,neg_neg]

end
end EAS.Mild
#print axioms EAS.Mild.rowTest_volume
#print axioms EAS.Mild.rowTest_smooth
#print axioms EAS.Mild.rowTest_word
#print axioms EAS.Mild.rowTest_deriv

