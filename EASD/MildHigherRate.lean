import EASD.MildRatePath
import EASD.MildAllOrders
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


variable {p w : Path (StateSpace n m) T}

omit [NeZero n] in
theorem lift_curve_derivative
    (he : ∀ s, observe n k (u s) = observe n m (p s))
    (hw : ∀ s, observe n k (v s) = observe n m (w s))
    (hd : ∀ s ∈ Ioo (0:ℝ) T, HasDerivAt (curve hT u) (curve hT v s) s)
    (ht : t ∈ Ioo (0:ℝ) T) :
    HasDerivAt (curve hT p) (curve hT w t) t :=
  @lift_time_derivative t T (StateSpace n k) (StateSpace n m) (BaseSpace n)
    _ (stateNormed n k) _ (stateNormed n m) (state_complete n m) _ _ _
    (observe n k) (observe n m) (observe_injective n m)
    (curve hT u) (curve hT v) (curve hT p) (curve hT w)
    (curve_continuous hT u) (curve_continuous hT w)
    (fun s => he (projIcc 0 T hT s)) (fun s => hw (projIcc 0 T hT s)) hd ht

theorem higher_mollified_rate (Z : StateSpace n k)
    (hu : (easKernel hk0 hk hs hd hε).Solves hT (freePath hk ε T (mollifyState μ hδ Z)) u)
    (hm : k ≤ m) (he : ∀ s, observe n k (u s) = observe n m (p s)) :
    ∃ w : Path (StateSpace n m) T,
      (∀ s, observe n k (ratePath hk0 hk hs hd μ ε u s) = observe n m (w s)) ∧
      ∀ t ∈ Ioo (0:ℝ) T, HasDerivAt (curve hT p) (curve hT w t) t := by
  have hc := shiftPath_smooth hT hk hk0 hs hd hε μ hδ Z hu
  have hr := rate_orbit hk hk0 hs hd μ hc ε
  obtain ⟨w,hw⟩ := higher_state_path hk hr (Classical.choice (spatial_of_orbit hk hr)) m hm
  exact ⟨w,hw,fun _ ht => lift_curve_derivative hT he hw
    (fun _ hs' => mollified_rate hT hk hk0 hs hd hε μ hδ Z hu hs') ht⟩

end
end EAS.Mild
#print axioms EAS.Mild.lift_curve_derivative
#print axioms EAS.Mild.higher_mollified_rate

