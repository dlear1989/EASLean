import EASD.MildGaussianOrbit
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
def freeOp (n k : ℕ) (t : ℝ) : StateSpace n k →L[ℝ] StateSpace n k :=
  if ht : 0 < t then (densityHeat n k ht).prodMap (velocityHeat n k ht)
  else ContinuousLinearMap.id ℝ _

theorem freeOp_apply (Z : StateSpace n k) (t : ℝ) :
    freeOp n k t Z = (freeDensity Z.1 t,freeVelocity Z.2 t) := by
  by_cases ht : 0 < t
  · simp only [freeOp,freeDensity,freeVelocity,dite_eq_left ht]; rfl
  · simp only [freeOp,freeDensity,freeVelocity,dite_eq_right ht]; rfl

variable [NeZero n] (hk : (n : ℝ) < 2 * k)
include hk in
theorem freeOp_continuous (Z : StateSpace n k) : Continuous (fun t => freeOp n k t Z) := by
  simp_rw [freeOp_apply]
  exact (freeDensity_continuous Z.1).prodMk (freeVelocity_continuous hk Z.2)

include hk in
theorem freeOp_bound (Z : StateSpace n k) (t : ℝ) : ‖freeOp n k t Z‖ ≤ ‖Z‖ := by
  rw [freeOp_apply]
  exact max_le_max (freeDensity_norm _ _) (freeVelocity_norm hk _ _)

include hk in
theorem freeOp_shift (Z : StateSpace n k) (t : ℝ) (a : Pt n) :
    shiftState (freeOp n k t Z) a = freeOp n k t (shiftState Z a) := by
  by_cases ht : 0 < t
  · apply observe_injective
    rw [observe_shift]
    have h := translated_free a hk one_pos (observe_shift Z a).symm t ⟨t,ht.le,le_rfl⟩
    simp only [freePath,ContinuousMap.coe_mk,one_mul] at h
    simp only [freeOp_apply]
    exact h
  · simp only [freeOp,dite_eq_right ht,ContinuousLinearMap.id_apply]

include hk in
theorem freeOp_gaussian (Z : StateSpace n k) (ht : 0 < t) :
    gaussianFlow t (shiftState Z) 0 = freeOp n k t Z := by
  have hc := shiftState_continuous hk Z
  have hb := fun a => shiftState_bound a Z
  apply observe_injective
  rw [freeOp_apply]
  simp only [freeDensity,freeVelocity,dite_eq_left ht]
  apply Prod.ext
  · let P := (ContinuousLinearMap.fst ℝ _ _).comp (observe n k)
    have he : P ∘ shiftState Z = fun a => shiftLp 1 a (massClass Z.1) :=
      funext fun a => shiftMass a Z.1
    have hh := @heat_project_orbit n t (StateSpace n k) (Mass n) _ (stateNormed n k)
      (state_complete n k) _ _ _ _ hc _ hb ht 0 P
    rw [he,heat_shift_orbit (finite_translation (by norm_num) _) ht] at hh
    exact hh
  · let P := (ContinuousLinearMap.snd ℝ _ _).comp (observe n k)
    have he : P ∘ shiftState Z = fun a => shiftLp ∞ a Z.2.val.1 := rfl
    have hh := @heat_project_orbit n t (StateSpace n k) (HeatLp n ∞ (Pt n)) _ (stateNormed n k)
      (state_complete n k) _ _ _ _ hc _ hb ht 0 P
    rw [he,heat_shift_orbit (velocity_translation hk Z.2) ht] at hh
    exact hh

end
end EAS.Mild
#print axioms EAS.Mild.freeOp
#print axioms EAS.Mild.freeOp_apply
#print axioms EAS.Mild.freeOp_continuous
#print axioms EAS.Mild.freeOp_bound
#print axioms EAS.Mild.freeOp_shift
#print axioms EAS.Mild.freeOp_gaussian