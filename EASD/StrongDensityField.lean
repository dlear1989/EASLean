import EASD.StrongDensityCap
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

attribute [local instance] stateNormed
local instance (n k : ℕ) (T : ℝ) : NormedSpace ℝ (Path (StateSpace n k) T) :=
  @pathNormed (StateSpace n k) _ (stateNormed n k) T
variable {T ε : ℝ} (hT : 0 ≤ T) [NeZero n] (hk : (n : ℝ) < 2 * k)
variable {σ δ : ℝ} (hs : 0 < σ) (hd : σ < n) (hε : 0 < ε)
    (μ : Mollifier n) (hδ : 0 < δ)
    {u : Path (StateSpace n (k+1)) T} {v : Path (StateSpace n (k+1)) T}

variable {Z : StateSpace n (k+1)} {hk : (n : ℝ) < 2 * k} {hs : 0 < σ} {hd : σ < n}
  {μ : Mollifier n} (b : TimedFamily hk hs hd μ Z)

variable {b : TimedFamily hk hs hd μ Z} (p : LocalExtraction b)

variable {p : LocalExtraction b} (w : BoundedLimit p)
open scoped NNReal

theorem BoundedLimit.field_eq (t : ℝ) :
    w.field t = densityVelocityCoefficients (orderBound hk) (w.state t).2 := by
  funext j
  apply wkpBaseCoordinateCLM_injective isOpen_univ
  apply Lp.ext
  simp only [domainMeasure,Measure.restrict_univ]
  let V := densityVelocityCoefficients (orderBound hk) (w.state t).2 j
  have ha := wholeSpaceRowCLM_ae ∞ (V.val (baseIndex n 1))
  have he : wholeSpaceRowCLM ∞ (V.val (baseIndex n 1)) =
      (mapHomogeneous (EuclideanSpace.proj j) (w.state t).2).val.1 :=
    densityVelocityCoefficients_base _ _ _
  rw [he] at ha
  have hb := (EuclideanSpace.proj j : Pt n →L[ℝ] ℝ).coeFn_compLpL (w.state t).2.val.1
  exact (velocityComponentW1_base_ae (velocityExponent (orderBound hk)) (w.state t).2 j).trans
    (hb.symm.trans ha)

omit [NeZero n] in
theorem row_mul_pair (φ : Test n) (u : DerivLp n ∞ univ) (v : Row2 n) :
    rowTest φ (u • v) =
      testedProductCLM ∞ 2 2 φ (wholeSpaceRowCLM ∞ u) (wholeSpaceRowCLM 2 v) := by
  rw [rowTest_volume,← wholeSpaceRowCLM_eq_equiv,density_pairing_pullback,domain_tested_product_pullback]

omit [NeZero n] in
theorem word_row (R : W^{m,2}(ℝ^n)) (a : DerivIndex n m) :
    sobolevWordVolumeCLM a.toList R = wholeSpaceRowCLM 2 (R.val a) := by
  simp only [sobolevWordVolumeCLM,ContinuousLinearMap.comp_apply,wordCoordinateCLM_of_le
    a.toList a.toList_length_le,wkpCoordinateCLM_apply,derivIndexOfList_toList]

omit [NeZero n] in
theorem word_pair (R : W^{m,2}(ℝ^n)) (a : DerivIndex n m) (φ : Test n) :
    rowTest φ (R.val a) = (-1 : ℝ)^a.toList.length *
      testPairing 2 (VectorValued.iteratedPartialDerivTest a.toList φ) (sobolevWordVolumeCLM [] R) := by
  rw [sobolev_word_test_identity R a.toList a.toList_length_le φ,word_row,wholeSpaceRowCLM_eq_equiv,
    rowTest_volume,← mul_assoc,← mul_pow]
  simp

end
end EAS.Mild
#print axioms EAS.Mild.BoundedLimit.field_eq
#print axioms EAS.Mild.row_mul_pair
#print axioms EAS.Mild.word_row
#print axioms EAS.Mild.word_pair

