import EASD.MildTranslate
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

variable (a : Pt n) {σ : ℝ}

def shiftBase (a : Pt n) : BaseSpace n →L[ℝ] BaseSpace n :=
  (shiftLp 1 a).toContinuousLinearMap.prodMap (shiftLp ∞ a).toContinuousLinearMap

theorem shift_flux (ht : 0 < t) (X : BaseSpace n) :
    gaussianFlow t (fun y => (shiftBase a X).1 y • (shiftBase a X).2 y) =
      translate a (gaussianFlow t (fun y => X.1 y • X.2 y)) := by
  apply gaussian_translate a ht
  filter_upwards [shift_ae a X.1,shift_ae a X.2] with x hx hy
  exact congrArg₂ (· • ·) hx hy

theorem shift_force (ht : 0 < t) (X : BaseSpace n) (σ : ℝ) :
    gaussianFlow t (physicalAlignment σ (shiftBase a X).1 (shiftBase a X).2) =
      translate a (gaussianFlow t (physicalAlignment σ X.1 X.2)) := by
  apply gaussian_translate a ht
  rw [← alignment_translate]
  exact physicalAlignment_congr (shift_ae a X.1) (shift_ae a X.2)

theorem shift_transport (ht : 0 < t) (X : BaseSpace n) (u : Pt n → Pt n) :
    gaussianFlow t (vectorAdvection (shiftBase a X).2 (translate a u)) =
      translate a (gaussianFlow t (vectorAdvection X.2 u)) := by
  apply gaussian_translate a ht
  rw [← adv_translate]
  filter_upwards [shift_ae a X.2] with x hx
  change vectorAdvection (shiftLp ∞ a X.2) _ x = _
  unfold vectorAdvection
  rw [hx]

theorem translate_difference {f g h : Pt n → Pt n} (he : f =ᵐ[volume] g - h) :
    translate a f =ᵐ[volume] translate a g - translate a h := by
  filter_upwards [translate_ae a he] with x hx
  exact hx

theorem translate_step (ht : 0 < t) {X Y : BaseSpace n} {u : Pt n → Pt n}
    (h : physicalStep σ t u X Y) :
    physicalStep σ t (translate a u) (shiftBase a X) (shiftBase a Y) := by
  constructor
  · apply (shift_ae a Y.1).trans
    apply (translate_ae a h.1).trans
    rw [shift_flux a ht]
    apply EventuallyEq.of_eq
    funext x
    unfold translate
    simp only [Pi.neg_apply,PDE.partialDeriv,fderiv_comp_add_right]
  · apply (shift_ae a Y.2).trans
    rw [shift_force a ht,shift_transport a ht]
    exact translate_difference a h.2

end
end EAS.Mild
#print axioms EAS.Mild.shiftBase
#print axioms EAS.Mild.shift_flux
#print axioms EAS.Mild.shift_force
#print axioms EAS.Mild.shift_transport
#print axioms EAS.Mild.translate_step
#print axioms EAS.Mild.translate_difference
