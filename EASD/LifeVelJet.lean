import EASD.LifeVelEmbed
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

open scoped NNReal
variable {T : ℝ}

variable [NeZero n] {σ S L : ℝ} {Z : StateSpace n (k+1)}
    (hk : (n : ℝ) < 2 * k) (hs : 0 < σ) (hd : σ < n)

variable (c : EulerPath σ Z T)
def EulerPath.uJet (t : ℝ) := fderiv ℝ (c.vel (pin c.positive.le t))
def EulerPath.uJet2 (t : ℝ) := fderiv ℝ (c.uJet t)
def EulerPath.G (t : ℝ) := supSize (c.uJet t)
def EulerPath.H (t : ℝ) := supSize (c.uJet2 t)

include hk
theorem EulerPath.jet_delta :
    ∃ B : ℝ, ∀ t r x,
      ‖c.uJet t x - c.uJet r x‖ ≤ B*‖(c.atTime t).2 - (c.atTime r).2‖ ∧
      ‖c.uJet2 t x - c.uJet2 r x‖ ≤ B*‖(c.atTime t).2 - (c.atTime r).2‖ := by
  obtain ⟨B,_,h⟩ := vel_uniform_embedding hk
  refine ⟨B,fun t r x => ?_⟩
  let a := projIcc 0 T c.positive.le t
  let b := projIcc 0 T c.positive.le r
  let U := (c.W a).2 - (c.W b).2
  have he : ⇑U.val.1 =ᵐ[volume] c.vel a - c.vel b :=
    (Lp.coeFn_sub _ _).trans ((c.velocity a).sub (c.velocity b))
  have hs := h U (c.vel a - c.vel b) ((c.spaceV a).sub (c.spaceV b)) he x
  have hd (z : ℝ) := (c.spaceV z).differentiable (by norm_num)
  have he' : fderiv ℝ (c.vel a - c.vel b) = c.uJet t - c.uJet r :=
    funext fun y => ((hd a y).hasFDerivAt.sub (hd b y).hasFDerivAt).fderiv
  have hh (z : ℝ) : Differentiable ℝ (c.uJet z) :=
    (show ContDiff ℝ 1 (c.uJet z) from
      (c.spaceV _).fderiv_right (by norm_num)).differentiable one_ne_zero
  rw [he',((hh t x).hasFDerivAt.sub (hh r x).hasFDerivAt).fderiv] at hs
  exact hs

end
end EAS.Mild
#print axioms EAS.Mild.EulerPath.jet_delta

