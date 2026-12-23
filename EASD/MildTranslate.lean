import EASD.ViscousStability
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

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (a : Pt n)

def translate (a : Pt n) (f : Pt n → F) := fun x => f (x+a)

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
theorem translate_ae {f g : Pt n → F} (h : f =ᵐ[volume] g) :
    translate a f =ᵐ[volume] translate a g :=
  (measurePreserving_add_right volume a).quasiMeasurePreserving.ae_eq_comp h

theorem shift_ae {p : ℝ≥0∞} [Fact (1 ≤ p)] (f : HeatLp n p F) :
    ⇑(shiftLp p a f) =ᵐ[volume] translate a f :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_add_right volume a)

theorem gaussian_translate (ht : 0 < t) {f g : Pt n → F}
    (h : g =ᵐ[volume] translate a f) :
    gaussianFlow t g = translate a (gaussianFlow t f) := by
  simp only [gaussianFlow,ite_eq_left ht]
  rw [convolution_congr (ContinuousLinearMap.lsmul ℝ ℝ) EventuallyEq.rfl h]
  funext x
  simp only [translate,convolution_def,sub_add_eq_add_sub]

theorem alignment_translate (σ : ℝ) (ρ : Pt n → ℝ) (u : Pt n → Pt n) :
    physicalAlignment σ (translate a ρ) (translate a u) =
      translate a (physicalAlignment σ ρ u) := by
  funext x
  simp only [physicalAlignment,translate]
  rw [← integral_add_right_eq_self (alignmentIntegrand σ ρ u (x+a)) a]
  simp only [alignmentIntegrand,translate,add_sub_add_right_eq_sub]

theorem adv_translate (u v : Pt n → Pt n) :
    vectorAdvection (translate a u) (translate a v) = translate a (vectorAdvection u v) := by
  funext x
  unfold translate
  simp only [vectorAdvection,PDE.partialDeriv,fderiv_comp_add_right]

end
end EAS.Mild
#print axioms EAS.Mild.translate
#print axioms EAS.Mild.translate_ae
#print axioms EAS.Mild.shift_ae
#print axioms EAS.Mild.gaussian_translate
#print axioms EAS.Mild.alignment_translate
#print axioms EAS.Mild.adv_translate