import EASD.MildSmooth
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




variable [NeZero n] (hk : (n : ℝ) < 2 * k) (hm : (n : ℝ) < 2 * m)
variable {σ ε : ℝ} (hk0 : 0 < k) (hm0 : 0 < m) (hs : 0 < σ) (hd : σ < n) (hε : 0 < ε)


def pathOperator {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {T : ℝ}
    (f : X → Path X T) (ha : ∀ x y, f (x+y) = f x + f y)
    (hs : ∀ (r : ℝ) x, f (r • x) = r • f x) (hb : ∀ x, ‖f x‖ ≤ ‖x‖) :
    X →L[ℝ] Path X T :=
  LinearMap.mkContinuous (⟨⟨f,ha⟩,hs⟩ : X →ₗ[ℝ] Path X T) 1
    (fun x => by rw [one_mul]; exact hb x)

set_option synthInstance.maxHeartbeats 150000
abbrev stateNormed (n k : ℕ) : NormedSpace ℝ (StateSpace n k) := by
  letI : NormedSpace ℝ (DensitySpace n k) := Submodule.normedSpace (densityGraph n k)
  letI : NormedSpace ℝ (VField n k) := Submodule.normedSpace (graph n (k+1) (Pt n))
  exact inferInstanceAs (NormedSpace ℝ (DensitySpace n k × VField n k))

def freeMap (hk : (n : ℝ) < 2 * k) (ε T : ℝ) :
    StateSpace n k →L[ℝ] Path (StateSpace n k) T := by
  refine @pathOperator (StateSpace n k) _ (stateNormed n k) T (freePath hk ε T) ?_ ?_ (freePath_norm hk ε T)
  ·
        intro Z W
        apply ContinuousMap.ext
        intro t
        by_cases ht : 0 < ε*t.val <;>
          simp [freePath,freeDensity,freeVelocity,ht,Prod.mk_add_mk]
        rfl
  ·
        intro r Z
        apply ContinuousMap.ext
        intro t
        by_cases ht : 0 < ε*t.val <;>
          simp [freePath,freeDensity,freeVelocity,ht]
        rfl

theorem freeMap_apply (ε T : ℝ) (Z : StateSpace n k) :
    freeMap hk ε T Z = freePath hk ε T Z := rfl

end
end EAS.Mild
#print axioms EAS.Mild.pathOperator
#print axioms EAS.Mild.freeMap
#print axioms EAS.Mild.freeMap_apply
#print axioms EAS.Mild.stateNormed
