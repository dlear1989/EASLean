import EASD.MildAdvectPhysical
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


def packAlign {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (B : X →L[ℝ] Y →L[ℝ] Y) :
    (X × Y) →L[ℝ] (X × Y) →L[ℝ] (X × Y) :=
  post (ContinuousLinearMap.inr ℝ X Y)
    (B.bilinearComp (ContinuousLinearMap.fst ℝ X Y) (ContinuousLinearMap.snd ℝ X Y))

def stateAlign (hk0 : 0 < k) (hk : (n : ℝ) < 2 * k) (hs : 0 < σ) (hd : σ < n) :
    StateSpace n k →L[ℝ] StateSpace n k →L[ℝ] StateSpace n k :=
  @packAlign (DensitySpace n k) (VField n k) _ (Submodule.normedSpace (densityGraph n k))
    _ (Submodule.normedSpace (graph n (k+1) (Pt n))) (forceCLM hk0 hk hs hd)

theorem force_shift (a : Pt n) (R : DensitySpace n k) (U : VField n k) :
    shiftGraph a (forceCLM hk0 hk hs hd R U) =
      forceCLM hk0 hk hs hd (shiftDensity a R) (shiftGraph a U) := by
  apply velocity_ext
  apply Lp.ext
  refine (shift_ae a _).trans ((translate_ae a (forceCLM_ae hk0 hk hs hd R U)).trans
    (EventuallyEq.trans ?_ (forceCLM_ae hk0 hk hs hd (shiftDensity a R) (shiftGraph a U)).symm))
  rw [shiftMass,← alignment_translate]
  exact (physicalAlignment_congr (shift_ae a (massClass R)) (shift_ae a U.val.1)).symm

theorem stateAlign_shift (a : Pt n) (X Y : StateSpace n k) :
    shiftState (stateAlign hk0 hk hs hd X Y) a =
      stateAlign hk0 hk hs hd (shiftState X a) (shiftState Y a) :=
  shift_zero_pair a _ _ (force_shift hk hk0 hs hd a X.1 Y.2)

theorem alignment_orbit (hu : ContDiff ℝ (⊤ : ℕ∞) (shiftPath u)) :
    ContDiff ℝ (⊤ : ℕ∞) (shiftPath (stateProduct (stateAlign hk0 hk hs hd) u u)) :=
  product_orbit _ (stateAlign_shift hk hk0 hs hd) hu hu

end
end EAS.Mild
#print axioms EAS.Mild.packAlign
#print axioms EAS.Mild.stateAlign
#print axioms EAS.Mild.force_shift
#print axioms EAS.Mild.stateAlign_shift
#print axioms EAS.Mild.alignment_orbit

