import EASD.MildVelocityMultiply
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


def sumPair {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (B : Fin n → X →L[ℝ] X →L[ℝ] X) := ∑ i, B i

omit [NeZero n] in
theorem sumPair_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (B : Fin n → X →L[ℝ] X →L[ℝ] X) (x y : X) :
    sumPair B x y = ∑ i, B i x y := by rw [sumPair,sum_apply,sum_apply]

def vectorRowMul (hk : (n : ℝ) < 2 * k) (μ : Mollifier n) (i : Fin n) :
    VField n k →L[ℝ] VField n k →L[ℝ] VField n k :=
  sumPair fun j : Fin n => post (fieldMap (injectAxis j)) (fieldRow hk μ i j)

omit [NeZero n] in
theorem sum_axes (x : Pt n) : (∑ j : Fin n, injectAxis j (x j)) = x := by
  ext i
  change (EuclideanSpace.proj i : Pt n →L[ℝ] ℝ) _ = _
  rw [map_sum]
  simp [injectAxis]

theorem vectorRowMul_ae (i : Fin n) (U V : VField n k) :
    ⇑(vectorRowMul hk μ i U V).val.1 =ᵐ[volume] fun x => U.val.1 x i • V.val.1 x := by
  let B := fun j : Fin n => post (fieldMap (injectAxis j)) (fieldRow hk μ i j)
  have he (j : Fin n) :
      ⇑(baseMap (B j U V)) =ᵐ[volume] fun x => injectAxis j (U.val.1 x i * V.val.1 x j) := by
    refine ((injectAxis j).coeFn_compLpL (fieldRow hk μ i j U V).val.1).trans ?_
    exact (fieldRow_ae hk μ i j U V).mono fun _ h => congrArg (injectAxis j) h
  change ⇑(baseMap (sumPair B U V)) =ᵐ[volume] _
  rw [sumPair_apply,map_sum]
  refine (Lp.coeFn_fun_finsetSum _ _).trans ?_
  filter_upwards [ae_all_iff.mpr he] with x hx
  exact (Finset.sum_congr rfl fun j _ => hx j).trans (sum_axes (U.val.1 x i • V.val.1 x))

theorem vectorRowMul_shift (i : Fin n) (a : Pt n) (U V : VField n k) :
    shiftGraph a (vectorRowMul hk μ i U V) =
      vectorRowMul hk μ i (shiftGraph a U) (shiftGraph a V) := by
  apply velocity_ext
  apply Lp.ext
  refine (shift_ae a _).trans ((translate_ae a (vectorRowMul_ae hk μ i U V)).trans
    (EventuallyEq.trans ?_ (vectorRowMul_ae hk μ i (shiftGraph a U) (shiftGraph a V)).symm))
  filter_upwards [shift_ae a U.val.1,shift_ae a V.val.1] with x hx hy
  change _ = shiftLp ∞ a U.val.1 x i • shiftLp ∞ a V.val.1 x
  rw [hx,hy]
  rfl

end
end EAS.Mild
#print axioms EAS.Mild.sumPair
#print axioms EAS.Mild.sumPair_apply
#print axioms EAS.Mild.vectorRowMul
#print axioms EAS.Mild.sum_axes
#print axioms EAS.Mild.vectorRowMul_ae
#print axioms EAS.Mild.vectorRowMul_shift

