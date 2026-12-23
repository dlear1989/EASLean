import EASD.MildVelocityTest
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


theorem advection_coordinate (U : VField n k) {b : Pt n → Pt n}
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) (he : ⇑U.val.1 =ᵐ[volume] b)
    (l : Fin n) (i : Fin n) :
    ⇑(homogeneousGradientBaseCLM hk i (mapHomogeneous (EuclideanSpace.proj l) U))
      =ᵐ[volume] PDE.partialDeriv i (fun x => b x l) := by
  let L := (EuclideanSpace.proj l : Pt n →L[ℝ] ℝ)
  rw [← homogeneousGradientCLM_base]
  exact homogeneousGradientCLM_smooth_base_ae hk i _ (L ∘ b) (L.contDiff.comp hb)
    ((L.coeFn_compLpL U.val.1).trans (he.mono fun _ h => congrArg L h))

theorem advect_test (U A : VField n k) {b : Pt n → Pt n}
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) (he : ⇑U.val.1 =ᵐ[volume] b)
    (ha : ⇑A.val.1 =ᵐ[volume] -vectorAdvection U.val.1 b)
    (l : Fin n) (φ : Test n) : baseTestU A l φ = -advTest hk U l φ := by
  let W := fun i : Fin n => (mapHomogeneous (EuclideanSpace.proj i) U).val.1
  let G := fun i : Fin n => homogeneousGradientBaseCLM hk i
    (mapHomogeneous (EuclideanSpace.proj l) U)
  let B := fun i : Fin n => (ContinuousLinearMap.mul ℝ ℝ).holderL volume ∞ ∞ ∞ (W i) (G i)
  have hh (i : Fin n) : ⇑(B i) =ᵐ[volume]
      fun x => U.val.1 x i * PDE.partialDeriv i (fun y => b y l) x := by
    refine ((ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := ∞) (W i) (G i)).trans ?_
    exact ((EuclideanSpace.proj i : Pt n →L[ℝ] ℝ).coeFn_compLpL U.val.1).mul
      (advection_coordinate hk U hb he l i)
  let L := (EuclideanSpace.proj l : Pt n →L[ℝ] ℝ)
  have h : (mapHomogeneous L A).val.1 = -(∑ i, B i) := by
    apply Lp.ext
    refine (L.coeFn_compLpL A.val.1).trans (EventuallyEq.trans ?_ (Lp.coeFn_neg _).symm)
    filter_upwards [ha,ae_all_iff.mpr hh,Lp.coeFn_fun_finsetSum Finset.univ B] with x hx h1 h2
    rw [hx,Pi.neg_apply,map_neg,Pi.neg_apply,h2]
    exact congrArg Neg.neg ((vectorAdvection_coordinate _ _ hb l x).trans
      (Finset.sum_congr rfl fun i _ => (h1 i).symm))
  change testPairing ∞ φ (mapHomogeneous L A).val.1 = -(∑ i, testPairing ∞ φ (B i))
  rw [h,map_neg,map_sum]

end
end EAS.Mild
#print axioms EAS.Mild.advection_coordinate
#print axioms EAS.Mild.advect_test

