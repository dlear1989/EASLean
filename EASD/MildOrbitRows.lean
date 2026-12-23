import EASD.MildPrimitiveRows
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

variable (L : StateSpace n k →L[ℝ] ℝ)
def orbitRows (hT : 0 ≤ T) (L : StateSpace n k →L[ℝ] ℝ)
    (u : Path (StateSpace n k) T) : Rows n :=
  fun a x t => L (shiftState (curve hT (derivativePath u a) t) x)

theorem orbitRows_eq (hu : ContDiff ℝ (⊤ : ℕ∞) (shiftPath u))
    (a : List (Fin n)) (t : ℝ) :
    (fun x => orbitRows hT L u a x t) =
      iteratedPartialDeriv a (L ∘ shiftState (curve hT u t)) := by
  let s := projIcc 0 T hT t
  have hc := smooth_at_time hu s
  have hh := @map_partials n (StateSpace n k) ℝ _ (stateNormed n k) _ _ L _ hc a
  refine Eq.trans ?_ hh.symm
  funext x
  exact congrArg L ((congrArg (fun Z => shiftState Z x) (derivativePath_apply hu a s)).trans
    (partial_state hc a x))

theorem orbitRows_space (hu : ContDiff ℝ (⊤ : ℕ∞) (shiftPath u)) :
    SpatialRows (orbitRows hT L u) := by
  constructor
  · intro a
    have hc : Continuous (fun z : Pt n × ℝ =>
        shiftPath (derivativePath u a) z.1 (projIcc 0 T hT z.2)) :=
      ((derivative_orbit hu a).continuous.comp continuous_fst).eval
        (continuous_projIcc.comp continuous_snd)
    exact L.continuous.comp hc
  · intro a t
    rw [orbitRows_eq hT L hu]
    have hc := smooth_at_time hu (projIcc 0 T hT t)
    have hh := @map_orbit n (StateSpace n k) ℝ _ (stateNormed n k) _ _ L _ hc
    exact (contDiff_top_iteratedPartialDeriv hh a).differentiable (by simp)
  · intro a i x t
    rw [orbitRows_eq hT L hu]
    exact (congrFun (orbitRows_eq hT L hu (i::a) t) x).symm

theorem orbitRows_time (hu : ContDiff ℝ (⊤ : ℕ∞) (shiftPath u))
    (hv : ContDiff ℝ (⊤ : ℕ∞) (shiftPath v)) (hd : PathD hT u v)
    (a : List (Fin n)) (x : Pt n) (ht : t ∈ Ioo (0:ℝ) T) :
    HasDerivAt (orbitRows hT L u a x) (orbitRows hT L v a x t) t :=
  @map_time t (StateSpace n k) ℝ _ (stateNormed n k) _ _
    (L.comp (stateTranslation n k x)) (curve hT (derivativePath u a))
    (curve hT (derivativePath v a) t) (pathD_partial hT hu hv hd a t ht)

end
end EAS.Mild
#print axioms EAS.Mild.orbitRows
#print axioms EAS.Mild.orbitRows_eq
#print axioms EAS.Mild.orbitRows_space
#print axioms EAS.Mild.orbitRows_time

