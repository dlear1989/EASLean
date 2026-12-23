import EASD.LifeVariable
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

open SobolevSpace.GraphSpace.DifferenceQuotient
variable (c : EulerPath σ Z T)

def EulerPath.P (t : ℝ) := supSize (fderiv ℝ (c.R t))

include hk
theorem density_uniform_gradient :
    ∃ B : ℝ, ∀ (R : W^{k+1,2}(ℝ^n)) (f : Pt n → ℝ), ContDiff ℝ 1 f →
      baseRepresentative R =ᵐ[volume] f → ∀ x, ‖fderiv ℝ f x‖ ≤ B*‖R‖ := by
  obtain ⟨D,_,hd⟩ := density_gradient_embedding_bound hk
  refine ⟨D,fun R f hc he x => ?_⟩
  apply (PDE.norm_fderiv_le_sum_norm_partialDeriv f x).trans
  apply le_trans _ ((le_add_of_nonneg_right (norm_nonneg _)).trans (hd R))
  unfold densityGradientSize
  apply Finset.sum_le_sum
  intro i _
  rw [densityGradientClass_eq_operator]
  have hf : baseRepresentative (partialDerivCLM i R) =ᵐ[volume] PDE.partialDeriv i f := by
    rw [baseRepresentative_partialDerivCLM]
    exact first_ae R i hc he
  exact continuous_class_bound _ (hc.continuous_partialDeriv i)
    ((sobolevBoundedBaseCLM_ae hk _).trans hf) x

theorem EulerPath.P_cont : Continuous c.P := by
  obtain ⟨B,h⟩ := density_uniform_gradient hk
  let W := fun t => densityHGraphCLM (c.atTime t).1
  have he (t) : baseRepresentative (W t) =ᵐ[volume] c.R t :=
    (mass_base (c.atTime t).1).symm.trans (c.density _)
  have hc (t) : ContDiff ℝ 1 (c.R t) := c.spaceR _
  refine supSize_cont (F:=fun t => fderiv ℝ (c.R t)) (A:=B) (W:=W)
    (densityHGraphCLM.continuous.comp c.atTime_cont.fst)
    (fun t => ⟨_,h _ _ (hc t) (he t)⟩) ?_
  intro t s x
  have ha : baseRepresentative (W t-W s) =ᵐ[volume] c.R t - c.R s := by
    have hh := Lp.coeFn_sub ((W t).val (baseIndex n (k+1))) ((W s).val (baseIndex n (k+1)))
    simp only [domainMeasure,Measure.restrict_univ] at hh
    exact hh.trans ((he t).sub (he s))
  have hd (t) := (hc t).differentiable one_ne_zero x
  have hb := h _ (c.R t - c.R s) ((hc t).sub (hc s)) ha x
  rw [((hd t).hasFDerivAt.sub (hd s).hasFDerivAt).fderiv] at hb
  exact hb

theorem EulerPath.P_le (t : ℝ) (x : Pt n) : ‖fderiv ℝ (c.R t) x‖ ≤ c.P t := by
  obtain ⟨_,_,h⟩ := c.rho_bounds hk
  exact le_supSize (fun y => (h _ (projIcc 0 T c.positive.le t).property y).2) x

end
end EAS.Mild
#print axioms EAS.Mild.density_uniform_gradient
#print axioms EAS.Mild.EulerPath.P_cont
#print axioms EAS.Mild.EulerPath.P_le

