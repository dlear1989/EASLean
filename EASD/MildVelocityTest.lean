import EASD.MildEasSource
import EASD.SmoothTransportTest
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
variable {u : Path (StateSpace n k) T}
variable {Z W : StateSpace n k}
variable {σ δ : ℝ} (hk0 : 0 < k) (hs : 0 < σ) (hd : σ < n) (hε : 0 < ε)
    (μ : Mollifier n) (hδ : 0 < δ) {v : Path (StateSpace n k) T}


open SobolevSpace.VectorValued

def testState (n k : ℕ) (l : Fin n) (φ : Test n) : StateSpace n k →L[ℝ] ℝ :=
  (testPairing ∞ φ).comp (((EuclideanSpace.proj l : Pt n →L[ℝ] ℝ).compLpL ∞ volume).comp
    ((ContinuousLinearMap.snd ℝ _ _).comp (observe n k)))

omit [NeZero n] in
theorem testState_apply (l : Fin n) (φ : Test n) (X : StateSpace n k) :
    testState n k l φ X = baseTestU X.2 l φ := rfl

omit [NeZero n] in
theorem testState_rep (l : Fin n) (φ : Test n) (X : StateSpace n k)
    {b : Pt n → Pt n} (he : ⇑X.2.val.1 =ᵐ[volume] b) :
    testState n k l φ X = ∫ x, φ x * b x l := by
  rw [testState_apply,baseTestU,testPairing_apply]
  apply integral_congr_ae
  let L := (EuclideanSpace.proj l : Pt n →L[ℝ] ℝ)
  filter_upwards [L.coeFn_compLp X.2.val.1,he] with x hx hx'
  exact congrArg (fun r : ℝ => φ x * r) (hx.trans (congrArg L hx'))

include hk in
theorem second_test (hu : ContDiff ℝ (⊤ : ℕ∞) (shiftPath u))
    (q : Spatial u) (s : Icc (0:ℝ) T) (l i : Fin n) (φ : Test n) :
    testState n k l φ (derivativePath u [i,i] s) =
      baseTestU (u s).2 l (iteratedPartialDerivTest [i,i] φ) := by
  let L := (EuclideanSpace.proj l : Pt n →L[ℝ] ℝ)
  have hc := eval_spatial q.smoothV s
  have hp := map_partials L hc [i,i]
  have hh := smooth_derivative_test _ (L.contDiff.comp hc) [i,i] φ
  rw [hp] at hh
  norm_num only [List.length_cons,List.length_nil,zero_add,neg_one_sq,one_mul] at hh
  rw [testState_rep l φ _ (velocity_derivative hk hu q s [i,i]),
    ← testState_apply, testState_rep _ _ _ (q.repV s)]
  exact hh

end
end EAS.Mild
#print axioms EAS.Mild.testState
#print axioms EAS.Mild.testState_apply
#print axioms EAS.Mild.testState_rep
#print axioms EAS.Mild.second_test

