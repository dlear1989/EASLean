import EASD.MildMollifiedOrbit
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

variable (a : Pt n) {p : ℝ≥0∞} [Fact (1 ≤ p)]
theorem shiftSob_bound (U : W^{m,p}(ℝ^n; ℝ)) : ‖shiftSob a U‖ ≤ ‖U‖ := by
  change ‖(shiftSob a U).val‖ ≤ ‖U.val‖
  apply PiLp.norm_mono
  intro i
  change ‖toDomain (shiftLp p a (toVolume (U.val i)))‖ ≤ _
  rw [LinearIsometry.norm_map,LinearIsometry.norm_map,LinearIsometry.norm_map]

theorem shiftState_bound (Z : StateSpace n k) : ‖shiftState Z a‖ ≤ ‖Z‖ := by
  have hh : ‖(shiftGraph a Z.2).val.2‖ ≤ ‖Z.2.val.2‖ := by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro i
    rw [shiftGraph_top]
    exact norm_le_pi_norm _ _
  exact max_le_max (max_le_max (shiftSob_bound a Z.1.val.1) (shiftSob_bound a Z.1.val.2))
    (max_le_max (shiftGraph_base a Z.2).le hh)

def induceMap {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (P : X →L[ℝ] Y) (hp : Function.Injective P)
    (Q : Y →L[ℝ] Y) (f : X → X) (he : ∀ x, P (f x) = Q (P x))
    (hb : ∀ x, ‖f x‖ ≤ ‖x‖) : X →L[ℝ] X := by
  let L : X →ₗ[ℝ] X :=
    { toFun := f
      map_add' := fun x y => hp (by rw [he,map_add,map_add,map_add,he,he])
      map_smul' := fun c x => hp (by simp only [he,map_smul,RingHom.id_apply]) }
  exact L.mkContinuous 1 (fun x => by rw [one_mul]; exact hb x)

def stateTranslation (n k : ℕ) (a : Pt n) : StateSpace n k →L[ℝ] StateSpace n k :=
  @induceMap (StateSpace n k) (BaseSpace n) _ (stateNormed n k) _ _
    (observe n k) (observe_injective n k) (shiftBase a) (fun Z => shiftState Z a)
    (fun Z => observe_shift Z a) (shiftState_bound a)

theorem stateTranslation_apply (Z : StateSpace n k) :
    stateTranslation n k a Z = shiftState Z a := rfl

end
end EAS.Mild
#print axioms EAS.Mild.shiftSob_bound
#print axioms EAS.Mild.shiftState_bound
#print axioms EAS.Mild.induceMap
#print axioms EAS.Mild.stateTranslation
#print axioms EAS.Mild.stateTranslation_apply