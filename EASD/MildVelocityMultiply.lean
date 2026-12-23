import EASD.MildDensityKernel
import EASD.HomogeneousProductOperator
import EASD.DensityRateContinuity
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


def fieldMap {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] (L : F →L[ℝ] G) :
    VelocitySpace n k F →L[ℝ] VelocitySpace n k G where
  toFun := mapHomogeneous L
  map_add' x y := velocity_base_injective (map_add (L.compLpL ∞ volume) x.val.1 y.val.1)
  map_smul' r x := velocity_base_injective (map_smul (L.compLpL ∞ volume) r x.val.1)
  cont := mapHomogeneous_continuous L

def fieldRow (hk : (n : ℝ) < 2 * k) (μ : Mollifier n) (i j : Fin n) :
    VField n k →L[ℝ] VField n k →L[ℝ] VelocitySpace n (k+1) ℝ :=
  (homogeneousProductCLM (Nat.succ_pos k) (show (n : ℝ) < 2 * ((k+1 : ℕ) : ℝ) by
    push_cast; linarith only [hk]) μ).bilinearComp
      (fieldMap (EuclideanSpace.proj i)) (fieldMap (EuclideanSpace.proj j))

theorem fieldRow_ae (i j : Fin n) (U V : VField n k) :
    ⇑(fieldRow hk μ i j U V).val.1 =ᵐ[volume] fun x => U.val.1 x i * V.val.1 x j := by
  let L := (EuclideanSpace.proj i : Pt n →L[ℝ] ℝ)
  let M := (EuclideanSpace.proj j : Pt n →L[ℝ] ℝ)
  have he : (n : ℝ) < 2 * ((k+1 : ℕ) : ℝ) := by push_cast; linarith only [hk]
  change ⇑(homogeneousProductCLM (Nat.succ_pos k) he μ (mapHomogeneous L U)
    (mapHomogeneous M V)).val.1 =ᵐ[volume] _
  rw [homogeneousProductCLM_eq]
  refine (homogeneousProductAmbient_base_ae (Nat.succ_pos k)
    (mapHomogeneous L U) (mapHomogeneous M V)).trans ?_
  exact (L.coeFn_compLpL U.val.1).mul (M.coeFn_compLpL V.val.1)

end
end EAS.Mild
#print axioms EAS.Mild.fieldMap
#print axioms EAS.Mild.fieldRow
#print axioms EAS.Mild.fieldRow_ae

