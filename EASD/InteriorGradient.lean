import EASD.InteriorPath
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
variable (c : InteriorPath σ Z T)

include hk
theorem InteriorPath.bounded_drho :
    ∃ f : Icc (0:ℝ) T → (Pt n →ᵇ (Pt n →L[ℝ] ℝ)), Continuous f ∧
      ∀ s, ⇑(f s) = fderiv ℝ (c.R s) := by
  obtain ⟨B,h⟩ := density_uniform_gradient hk
  let W := fun s => densityHGraphCLM (c.W s).1
  have he (s : Icc (0:ℝ) T) : baseRepresentative (W s) =ᵐ[volume] c.R s :=
    (mass_base (c.W s).1).symm.trans ((c.reps s).1)
  have hc (s : Icc (0:ℝ) T) := (c.reg s).1
  refine bounded_path (A:=B) (W:=W) (densityHGraphCLM.continuous.comp c.W.continuous.fst)
    (fun s => (hc s).continuous_fderiv one_ne_zero)
    (fun s => ⟨_,h _ _ (hc s) (he s)⟩) ?_
  intro t s x
  have ha : baseRepresentative (W t-W s) =ᵐ[volume] c.R t - c.R s := by
    have hh := Lp.coeFn_sub ((W t).val (baseIndex n (k+1))) ((W s).val (baseIndex n (k+1)))
    simp only [domainMeasure,Measure.restrict_univ] at hh
    exact hh.trans ((he t).sub (he s))
  have hd (t : Icc (0:ℝ) T) := (hc t).differentiable one_ne_zero x
  have hb := h _ (c.R t - c.R s) ((hc t).sub (hc s)) ha x
  rw [((hd t).hasFDerivAt.sub (hd s).hasFDerivAt).fderiv] at hb
  exact hb


theorem InteriorPath.bounded_dvel :
    ∃ f : Icc (0:ℝ) T → (Pt n →ᵇ (Pt n →L[ℝ] Pt n)), Continuous f ∧
      ∀ s, ⇑(f s) = fderiv ℝ (c.V s) := by
  obtain ⟨B,_,h⟩ := vel_uniform_embedding hk
  refine bounded_path (A:=B) c.W.continuous.snd
    (fun s => (c.reg s).2.continuous_fderiv (by norm_num)) ?_ ?_
  · intro s
    exact ⟨_,fun x => (h (c.W s).2 _ (c.reg s).2 (c.reps s).2 x).1⟩
  · intro s t x
    let U := (c.W s).2 - (c.W t).2
    have he : ⇑U.val.1 =ᵐ[volume] c.V s - c.V t :=
      (Lp.coeFn_sub _ _).trans ((c.reps s).2.sub (c.reps t).2)
    have H := (h U (c.V s - c.V t) ((c.reg s).2.sub (c.reg t).2) he x).1
    have hd (z : ℝ) := ((c.reg z).2.differentiable (by norm_num) x).hasFDerivAt
    rw [((hd s).sub (hd t)).fderiv] at H
    exact H

end
end EAS.Mild
#print axioms EAS.Mild.InteriorPath.bounded_drho
#print axioms EAS.Mild.InteriorPath.bounded_dvel

