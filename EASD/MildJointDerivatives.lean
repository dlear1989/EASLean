import EASD.MildSpatialRowsTime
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
variable {T ε : ℝ} (hT : 0 ≤ T) 
variable {u : Path (StateSpace n k) T}
variable {Z W : StateSpace n k}

variable {F G : Rows n}

theorem rows_succ (h : SpatialRows F)
    (ht : ∀ a x s, HasDerivAt (F a x) (G a x s) s)
    (hf : ∀ a, ContDiff ℝ m (F a).uncurry) (hg : ∀ a, ContDiff ℝ m (G a).uncurry)
    (a : List (Fin n)) : ContDiff ℝ (m+1 : ℕ) (F a).uncurry := by
  let B := fun x s => ContinuousLinearMap.toSpanSingleton ℝ (G a x s)
  have hc : ContDiff ℝ m B.uncurry := by
    apply contDiff_clm_apply_iff.mpr
    intro v
    exact (hg a).const_smul v
  have ha := spaceD_smooth h hf a
  let D := fun z : Pt n × ℝ => ((spaceD F a).uncurry z).coprod (B.uncurry z)
  have hd (z : Pt n × ℝ) : HasFDerivAt (F a).uncurry (D z) z :=
    (hasStrictFDerivAt_uncurry_coprod (f := F a) (f₁ := spaceD F a) (f₂ := B)
      (Eventually.of_forall fun p => (h.diff a p.2 p.1).hasFDerivAt)
      (Eventually.of_forall fun p => (ht a p.1 p.2).hasFDerivAt)
      (ha.continuous.continuousAt (x := z)) hc.continuous.continuousAt).hasFDerivAt
  rw [Nat.cast_succ,contDiff_succ_iff_fderiv]
  refine ⟨fun z => (hd z).differentiableAt,by simp,?_⟩
  rw [show fderiv ℝ (F a).uncurry = D from funext fun z => (hd z).fderiv]
  apply contDiff_clm_apply_iff.mpr
  intro v
  exact ((contDiff_clm_apply_iff.mp ha) v.1).add ((contDiff_clm_apply_iff.mp hc) v.2)

theorem rows_integrated (h : SpatialRows F)
    (ht : ∀ a x s, HasDerivAt (F a x) (G a x s) s)
    (hg : ∀ a, ContDiff ℝ m (G a).uncurry) :
    ∀ a, ContDiff ℝ (m+1 : ℕ) (F a).uncurry := by
  induction m with
  | zero => exact rows_succ h ht (fun a => contDiff_zero.mpr (h.cont a)) hg
  | succ m ih => exact rows_succ h ht (ih (fun a => (hg a).of_le (by simp))) hg

end
end EAS.Mild
#print axioms EAS.Mild.rows_succ
#print axioms EAS.Mild.rows_integrated

