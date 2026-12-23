import PDE.Spaces.Sobolev.Calculus.DifferenceQuotient.WeakDerivative
import EASD.StrongOneTime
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




open SobolevSpace.GraphSpace.DifferenceQuotient
def spatialDQ (i : Fin n) (h : ℝ) (f : Pt n → ℝ) (x : Pt n) :=
  h⁻¹ * (f (x + coordinateStep i h) - f x)

def driftR (f : Pt n → ℝ) (u : Pt n → Pt n) (x : Pt n) :=
  -fderiv ℝ f x (u x) - f x * PDE.divergence u x

def sourceDQ (i : Fin n) (h : ℝ) (f : Pt n → ℝ) (u : Pt n → Pt n) (x : Pt n) :=
  let y := x + coordinateStep i h
  (-h⁻¹) * (fderiv ℝ f y (u y - u x) + f y * (PDE.divergence u y - PDE.divergence u x))

theorem spatialDQ_reg (i : Fin n) (h : ℝ) {f : Pt n → ℝ} (hf : ContDiff ℝ 1 f) :
    ContDiff ℝ 1 (spatialDQ i h f) :=
  contDiff_const.mul ((hf.comp (contDiff_id.add contDiff_const)).sub hf)

theorem spatialDQ_transport (i : Fin n) (h : ℝ) {f : Pt n → ℝ} (hf : ContDiff ℝ 1 f)
    (u : Pt n → Pt n) (x : Pt n) :
    spatialDQ i h (driftR f u) x =
      driftR (spatialDQ i h f) u x + sourceDQ i h f u x := by
  let y := coordinateStep i h
  have ha := (hf.differentiable one_ne_zero (x+y)).hasFDerivAt.comp x
    ((hasFDerivAt_id x).add_const y)
  have he : HasFDerivAt (fun z => f (z+y)) (fderiv ℝ f (x+y)) x := by
    simp at ha
    exact ha
  have hd : HasFDerivAt (spatialDQ i h f)
      (h⁻¹ • (fderiv ℝ f (x+y) - fderiv ℝ f x)) x :=
    (he.sub (hf.differentiable one_ne_zero x).hasFDerivAt).const_smul h⁻¹
  unfold driftR sourceDQ
  rw [hd.fderiv]
  simp only [spatialDQ,smul_apply,sub_apply,
    smul_eq_mul,map_sub,y]
  ring

end
end EAS.Mild
#print axioms EAS.Mild.spatialDQ_reg
#print axioms EAS.Mild.spatialDQ_transport

