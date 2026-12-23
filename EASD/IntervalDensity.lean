import EASD.IntervalBase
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

open scoped BoundedContinuousFunction
variable (c : EulerPath σ Z T)
include hk
theorem EulerPath.bounded_drho :
    ∃ f : Icc (0:ℝ) T → (Pt n →ᵇ (Pt n →L[ℝ] ℝ)), Continuous f ∧
      ∀ s, ⇑(f s) = fderiv ℝ (c.rho s) := by
  obtain ⟨B,h⟩ := density_uniform_gradient hk
  let W := fun s => densityHGraphCLM (c.W s).1
  have he (s : Icc (0:ℝ) T) : baseRepresentative (W s) =ᵐ[volume] c.rho s :=
    (mass_base (c.W s).1).symm.trans (c.density s)
  have hc (s : Icc (0:ℝ) T) := c.spaceR s
  refine bounded_path (A:=B) (W:=W) (densityHGraphCLM.continuous.comp c.W.continuous.fst)
    (fun s => (hc s).continuous_fderiv one_ne_zero)
    (fun s => ⟨_,h _ _ (hc s) (he s)⟩) ?_
  intro t s x
  have ha : baseRepresentative (W t-W s) =ᵐ[volume] c.rho t - c.rho s := by
    have hh := Lp.coeFn_sub ((W t).val (baseIndex n (k+1))) ((W s).val (baseIndex n (k+1)))
    simp only [domainMeasure,Measure.restrict_univ] at hh
    exact hh.trans ((he t).sub (he s))
  have hd (t : Icc (0:ℝ) T) := (hc t).differentiable one_ne_zero x
  have hb := h _ (c.rho t - c.rho s) ((hc t).sub (hc s)) ha x
  rw [((hd t).hasFDerivAt.sub (hd s).hasFDerivAt).fderiv] at hb
  exact hb

end
end EAS.Mild
#print axioms EAS.Mild.EulerPath.bounded_drho

