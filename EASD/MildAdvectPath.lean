import EASD.MildVelocityRow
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
variable {u : Path (StateSpace n k) T}
variable {Z W : StateSpace n k}
variable {σ δ : ℝ} (hk0 : 0 < k) (hs : 0 < σ) (hd : σ < n) (hε : 0 < ε)
    (μ : Mollifier n) (hδ : 0 < δ) {v : Path (StateSpace n k) T}


def packRow {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (B : Y →L[ℝ] Y →L[ℝ] Y) :
    (X × Y) →L[ℝ] (X × Y) →L[ℝ] (X × Y) :=
  post (ContinuousLinearMap.inr ℝ X Y)
    (B.bilinearComp (ContinuousLinearMap.snd ℝ X Y) (ContinuousLinearMap.snd ℝ X Y))

def stateRow (hk : (n : ℝ) < 2 * k) (μ : Mollifier n) (i : Fin n) :
    StateSpace n k →L[ℝ] StateSpace n k →L[ℝ] StateSpace n k :=
  @packRow (DensitySpace n k) (VField n k) _ (Submodule.normedSpace (densityGraph n k))
    _ (Submodule.normedSpace (graph n (k+1) (Pt n))) (vectorRowMul hk μ i)

omit [NeZero n] in
theorem shift_zero_pair (a : Pt n) (U V : VField n k) (h : shiftGraph a U = V) :
    shiftState ((0 : DensitySpace n k),U) a = (0,V) := by
  have hh : shiftState (0 : StateSpace n k) a = 0 := map_zero (stateTranslation n k a)
  have hr := congrArg Prod.fst hh
  exact Prod.ext hr h

theorem stateRow_shift (i : Fin n) (a : Pt n) (X Y : StateSpace n k) :
    shiftState (stateRow hk μ i X Y) a = stateRow hk μ i (shiftState X a) (shiftState Y a) :=
  shift_zero_pair a _ _ (vectorRowMul_shift hk μ i a X.2 Y.2)

def advectSource (hk : (n : ℝ) < 2 * k) (μ : Mollifier n) (u : Path (StateSpace n k) T) :=
  -(∑ i : Fin n, stateProduct (stateRow hk μ i) u (derivativePath u [i]))

theorem advectSource_orbit (hu : ContDiff ℝ (⊤ : ℕ∞) (shiftPath u)) :
    ContDiff ℝ (⊤ : ℕ∞) (shiftPath (advectSource hk μ u)) :=
  neg_sum_orbit (fun i => stateProduct (stateRow hk μ i) u (derivativePath u [i]))
    (fun i => product_orbit _ (stateRow_shift hk μ i) hu (derivative_orbit hu [i]))

end
end EAS.Mild
#print axioms EAS.Mild.packRow
#print axioms EAS.Mild.stateRow
#print axioms EAS.Mild.shift_zero_pair
#print axioms EAS.Mild.stateRow_shift
#print axioms EAS.Mild.advectSource
#print axioms EAS.Mild.advectSource_orbit

