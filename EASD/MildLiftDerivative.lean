import EASD.MildVelocityEquation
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


section
variable {X Y F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

omit [NeZero n] in
theorem lift_time_derivative (P : X →L[ℝ] F) (Q : Y →L[ℝ] F)
    (hi : Function.Injective Q) (f g : ℝ → X) (v w : ℝ → Y)
    (hf : Continuous f) (hw : Continuous w)
    (hv : ∀ s, P (f s) = Q (v s)) (hg : ∀ s, P (g s) = Q (w s))
    (hd : ∀ s ∈ Ioo (0:ℝ) T, HasDerivAt f (g s) s)
    (ht : t ∈ Ioo (0:ℝ) T) : HasDerivAt v (w t) t := by
  have he (r : ℝ) (hr : r ∈ Ioo (0:ℝ) T) :
      v r = v 0 + ∫ s in (0:ℝ)..r, w s := by
    have hh : (∫ s in (0:ℝ)..r, Q (w s)) = P (f r) - P (f 0) := by
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.1.le
        (P.continuous.comp hf).continuousOn
        (fun s hs => by
          rw [← hg]
          exact P.hasFDerivAt.comp_hasDerivAt s (hd s ⟨hs.1,hs.2.trans hr.2⟩))
        ((Q.continuous.comp hw).intervalIntegrable _ _)
    apply hi
    rw [map_add,← Q.intervalIntegral_comp_comm (hw.intervalIntegrable _ _),
      hh,← hv,← hv,add_sub_cancel]
  have hh := intervalIntegral.integral_hasDerivAt_right (hw.intervalIntegrable 0 t)
    (hw.stronglyMeasurableAtFilter _ _) hw.continuousAt
  apply (hh.const_add (v 0)).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
  exact he r hr
end

end
end EAS.Mild
#print axioms EAS.Mild.lift_time_derivative

