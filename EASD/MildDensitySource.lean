import EASD.MildStateFlux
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

omit [NeZero n] in
theorem derivative_orbit (hu : ContDiff ℝ (⊤ : ℕ∞) (shiftPath u)) (α : List (Fin n)) :
    ContDiff ℝ (⊤ : ℕ∞) (shiftPath (derivativePath u α)) := by
  have he : shiftPath (derivativePath u α) = iteratedPartialDeriv α (shiftPath u) := by
    funext a
    apply ContinuousMap.ext
    intro s
    have hh := @eval_partials n T (StateSpace n k) _ (stateNormed n k) (shiftPath u) hu s α
    exact (congrArg (fun Z => shiftState Z a) (derivativePath_apply hu α s)).trans
      ((partial_state (smooth_at_time hu s) α a).trans (congrFun hh a))
  rw [he]
  exact contDiff_top_iteratedPartialDeriv hu α

omit [NeZero n] in
theorem mapped_sum {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (L : X →L[ℝ] X) (f g : Fin n → Path X T) (he : ∀ i s, g i s = L (f i s))
    (s : Icc (0:ℝ) T) : L ((-(∑ i, f i)) s) = (-(∑ i, g i)) s := by
  simp only [ContinuousMap.neg_apply,ContinuousMap.sum_apply,map_neg,map_sum,he]

omit [NeZero n] in
theorem shiftPath_sum (f : Fin n → Path (StateSpace n k) T) :
    shiftPath (-(∑ i, f i)) = fun a => -(∑ i, shiftPath (f i) a) := by
  funext a
  apply ContinuousMap.ext
  intro s
  exact @mapped_sum n T (StateSpace n k) _ (stateNormed n k)
    (stateTranslation n k a) f (fun i => shiftPath (f i) a) (fun _ _ => rfl) s

omit [NeZero n] in
theorem neg_sum_orbit (f : Fin n → Path (StateSpace n k) T)
    (hf : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (shiftPath (f i))) :
    ContDiff ℝ (⊤ : ℕ∞) (shiftPath (-(∑ i, f i))) := by
  rw [shiftPath_sum]
  exact (ContDiff.sum (fun i _ => hf i)).neg

def densitySource (hk : (n : ℝ) < 2 * k) (u : Path (StateSpace n k) T) :=
  -(∑ i : Fin n, derivativePath (stateProduct (stateFlux hk i) u u) [i])

theorem densitySource_orbit (hu : ContDiff ℝ (⊤ : ℕ∞) (shiftPath u)) :
    ContDiff ℝ (⊤ : ℕ∞) (shiftPath (densitySource hk u)) :=
  neg_sum_orbit (fun i => derivativePath (stateProduct (stateFlux hk i) u u) [i])
    (fun i => derivative_orbit (flux_orbit hk i hu) [i])

end
end EAS.Mild
#print axioms EAS.Mild.derivative_orbit
#print axioms EAS.Mild.mapped_sum
#print axioms EAS.Mild.shiftPath_sum
#print axioms EAS.Mild.neg_sum_orbit
#print axioms EAS.Mild.densitySource
#print axioms EAS.Mild.densitySource_orbit