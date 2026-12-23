import EASD.MildClassicalEquations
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

def PathD (hT : 0 ≤ T) (u v : Path (StateSpace n k) T) :=
  ∀ t ∈ Ioo (0:ℝ) T, HasDerivAt (curve hT u) (curve hT v t) t

theorem pathD_integral {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (f g : ℝ → X) (hf : Continuous f) (hg : Continuous g)
    (hd : ∀ s ∈ Ioo (0:ℝ) T, HasDerivAt f (g s) s)
    (ht : t ∈ Icc (0:ℝ) T) :
    f t - f 0 = ∫ s in (0:ℝ)..t, g s :=
  (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hf.continuousOn
    (fun s hs => hd s ⟨hs.1,hs.2.trans_le ht.2⟩) (hg.intervalIntegrable _ _)).symm

theorem integral_pathD {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (f g : ℝ → X) (hg : Continuous g)
    (he : ∀ t ∈ Icc (0:ℝ) T, f t - f 0 = ∫ s in (0:ℝ)..t, g s)
    (ht : t ∈ Ioo (0:ℝ) T) :
    HasDerivAt f (g t) t := by
  have hh := intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 t)
    (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt
  apply (hh.add_const (f 0)).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
  exact sub_eq_iff_eq_add.mp (he r (Ioo_subset_Icc_self hr))

def pathIntegral (hT : 0 ≤ T) (t : ℝ) : Path (StateSpace n k) T →L[ℝ] StateSpace n k :=
  @sourceMap T (StateSpace n k) _ (stateNormed n k) hT
    (fun _ => ContinuousLinearMap.id ℝ _) (curve_continuous hT) (fun _ _ => le_rfl) t

theorem shift_integral (v : Path (StateSpace n k) T) (t : ℝ) :
    shiftState (pathIntegral (n := n) (k := k) hT t v) = pathIntegral (n := n) (k := k) hT t ∘ shiftPath v := by
  funext a
  exact @commute_source (StateSpace n k) _ (stateNormed n k) (state_complete n k)
    (stateTranslation n k a) t (curve hT v) (curve hT (shiftPath v a))
    (curve_continuous hT v) (fun _ => rfl)

end
end EAS.Mild
#print axioms EAS.Mild.PathD
#print axioms EAS.Mild.pathD_integral
#print axioms EAS.Mild.integral_pathD
#print axioms EAS.Mild.pathIntegral
#print axioms EAS.Mild.shift_integral

