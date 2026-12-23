import EASD.MildTimePath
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

theorem partial_sub {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (A : Pt n → X →L[ℝ] X) (x y : X)
    (hx : ContDiff ℝ (⊤ : ℕ∞) (fun a => A a x))
    (hy : ContDiff ℝ (⊤ : ℕ∞) (fun a => A a y)) (α : List (Fin n)) :
    iteratedPartialDeriv α (fun a => A a (x-y)) 0 =
      iteratedPartialDeriv α (fun a => A a x) 0 - iteratedPartialDeriv α (fun a => A a y) 0 := by
  simp_rw [map_sub]
  exact congrFun (iteratedPartialDeriv_sub_of_contDiff α (hx.of_le (by simp))
    (hy.of_le (by simp))) 0

theorem integral_partial (hv : ContDiff ℝ (⊤ : ℕ∞) (shiftPath v))
    (α : List (Fin n)) (t : ℝ) :
    iteratedPartialDeriv α (shiftState (pathIntegral (n := n) (k := k) hT t v)) 0 =
      pathIntegral (n := n) (k := k) hT t (derivativePath v α) := by
  have hh := @map_partials n (Path (StateSpace n k) T) (StateSpace n k) _
    (@pathNormed (StateSpace n k) _ (stateNormed n k) T) _ (stateNormed n k)
    (pathIntegral (n := n) (k := k) hT t) (shiftPath v) hv α
  have he := shift_integral hT v t
  exact (congrArg (fun f : Pt n → StateSpace n k => iteratedPartialDeriv α f 0) he).trans
    (congrFun hh 0)

theorem pathD_partial (hu : ContDiff ℝ (⊤ : ℕ∞) (shiftPath u))
    (hv : ContDiff ℝ (⊤ : ℕ∞) (shiftPath v)) (hd : PathD hT u v) (α : List (Fin n)) :
    PathD hT (derivativePath u α) (derivativePath v α) := by
  intro t ht
  refine @integral_pathD t T (StateSpace n k) _ (stateNormed n k) (state_complete n k)
    (curve hT (derivativePath u α)) (curve hT (derivativePath v α))
    (curve_continuous hT _) ?_ ht
  intro r hr
  let s := projIcc 0 T hT r
  let z := projIcc 0 T hT 0
  have he : u s - u z = pathIntegral (n := n) (k := k) hT r v :=
    @pathD_integral r T (StateSpace n k) _ (stateNormed n k) (state_complete n k)
      (curve hT u) (curve hT v) (curve_continuous hT u) (curve_continuous hT v) hd hr
  have hh := @partial_sub n (StateSpace n k) _ (stateNormed n k)
    (stateTranslation n k) (u s) (u z) (smooth_at_time hu s) (smooth_at_time hu z) α
  have hs : derivativePath u α s - derivativePath u α z =
      iteratedPartialDeriv α (shiftState (u s - u z)) 0 :=
    (congrArg₂ (· - ·) (derivativePath_apply hu α s) (derivativePath_apply hu α z)).trans
    hh.symm
  have ha := congrArg (fun X : StateSpace n k => iteratedPartialDeriv α (shiftState X) 0) he
  have hb := (hs.trans ha).trans (integral_partial hT hv α r)
  exact hb

end
end EAS.Mild
#print axioms EAS.Mild.partial_sub
#print axioms EAS.Mild.integral_partial
#print axioms EAS.Mild.pathD_partial

