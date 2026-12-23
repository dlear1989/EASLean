import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.FDeriv.Partial
import EASD.MildTimeBootstrap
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

abbrev Rows (n : ℕ) := List (Fin n) → Pt n → ℝ → ℝ

structure SpatialRows (F : Rows n) : Prop where
  cont : ∀ a, Continuous (F a).uncurry
  diff : ∀ a t, Differentiable ℝ (fun x => F a x t)
  axis : ∀ a i x t, PDE.partialDeriv i (fun y => F a y t) x = F (i::a) x t

def spaceD (F : Rows n) (a : List (Fin n)) (x : Pt n) (s : ℝ) :=
  fderiv ℝ (fun y => F a y s) x

variable {F G : Rows n}
theorem spaceD_smooth (h : SpatialRows F)
    (hc : ∀ a, ContDiff ℝ m (F a).uncurry) (a : List (Fin n)) :
    ContDiff ℝ m (spaceD F a).uncurry := by
  apply contDiff_clm_apply_iff.mpr
  intro v
  have he : (fun z : Pt n × ℝ => spaceD F a z.1 z.2 v) =
      fun z => ∑ i : Fin n, v i • (F (i::a)).uncurry z := by
    funext z
    unfold spaceD
    rw [fderiv_apply_eq_sum_smul_partialDeriv]
    exact Finset.sum_congr rfl fun i _ => congrArg (fun r : ℝ => v i • r) (h.axis a i z.1 z.2)
  rw [show (fun z => (spaceD F a).uncurry z v) = _ from he]
  exact ContDiff.sum (fun i _ => (hc (i::a)).const_smul (v i))

theorem spaceD_cont (h : SpatialRows F) (a : List (Fin n)) :
    Continuous (spaceD F a).uncurry :=
  (spaceD_smooth (m := 0) h (fun b => contDiff_zero.mpr (h.cont b)) a).continuous

end
end EAS.Mild
#print axioms EAS.Mild.Rows
#print axioms EAS.Mild.SpatialRows
#print axioms EAS.Mild.spaceD
#print axioms EAS.Mild.spaceD_smooth
#print axioms EAS.Mild.spaceD_cont

