import EASD.LifeHighReduce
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

omit [NeZero n] in
theorem scalar_sup_rep (f : Lp ℝ ∞ (volume : Measure (Pt n))) {g : Pt n → ℝ}
    (he : ⇑f =ᵐ[volume] g) {M : ℝ} (hm : 0 ≤ M) (hg : ∀ x, ‖g x‖ ≤ M) :
    ‖f‖ ≤ M := by
  have hb : ∀ᵐ x ∂volume, ‖f x‖ ≤ M := he.mono fun x h => h.symm ▸ hg x
  rw [Lp.norm_def,eLpNorm_exponent_top (Lp.aestronglyMeasurable _)]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (eLpNormEssSup_le_of_ae_bound hb)).trans_eq (ENNReal.toReal_ofReal hm)

theorem scalar_jac_rep {m : ℕ} (hm : (n : ℝ) < 2 * m)
    (i : Fin n) (U : VelocitySpace n (m+1) ℝ) (u : Pt n → ℝ)
    (hu : ContDiff ℝ 1 u) (hU : ⇑U.val.1 =ᵐ[volume] u) :
    ⇑(homogeneousGradientBaseCLM hm i U) =ᵐ[volume] PDE.partialDeriv i u := by
  have hw : HasWeakDerivativeOn univ [i] U.val.1 (PDE.partialDeriv i u) := by
    apply (hasWeakDerivativeOn_iteratedPartialDeriv_finite (Ω:=univ) [i]
      (by simpa using hu : ContDiff ℝ (([i] : List (Fin n)).length : ℕ∞) u)).congr_ae
    · simpa only [domainMeasure, Measure.restrict_univ] using hU.symm
    · exact Filter.EventuallyEq.rfl
  simpa only [domainMeasure, Measure.restrict_univ] using
    (homogeneousGradientBaseCLM_weak hm i U).unique_ae isOpen_univ hw

theorem EulerPath.jac_class (a : Icc (0:ℝ) T) :
    weakJacobianSize (orderBound hk) (c.W a).2 ≤ (n:ℝ)*(n*c.G a) := by
  have hb (i j : Fin n) :
      ‖homogeneousGradientBaseCLM (orderBound hk) i
        (mapHomogeneous (EuclideanSpace.proj j) (c.W a).2)‖ ≤ c.G a := by
    let L : Pt n →L[ℝ] ℝ := EuclideanSpace.proj j
    have hc : ContDiff ℝ 1 (L ∘ c.vel a) :=
      (L.contDiff.comp (c.spaceV a)).of_le (by norm_num)
    have he : ⇑(mapHomogeneous L (c.W a).2).val.1 =ᵐ[volume] L ∘ c.vel a :=
      by
        filter_upwards [L.coeFn_compLp (c.W a).2.val.1,c.velocity a] with x hx hy
        exact hx.trans (congrArg L hy)
    apply scalar_sup_rep _ (scalar_jac_rep (orderBound hk) i _ _ hc he) (c.jet_pos hk a).1
    intro x
    have hd := (c.spaceV a).differentiable (by norm_num) x
    have ha := (c.jet_le hk a x).1
    unfold EulerPath.uJet at ha
    rw [pin_eq c.positive.le a.property] at ha
    apply (PDE.norm_partialDeriv_le_norm_fderiv _ _ _).trans
    rw [(L.hasFDerivAt.comp x hd.hasFDerivAt).fderiv]
    exact (L.opNorm_comp_le _).trans ((mul_le_of_le_one_left (norm_nonneg _)
      (show ‖L‖ ≤ 1 from ContinuousLinearMap.opNorm_le_bound _ zero_le_one
        (fun v => by rw [one_mul]; exact PiLp.norm_apply_le v j))).trans ha)
  unfold weakJacobianSize
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
    Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
      Finset.sum_le_sum (s:=Finset.univ) (fun j _ => hb i j))

end
end EAS.Mild
#print axioms EAS.Mild.scalar_sup_rep
#print axioms EAS.Mild.scalar_jac_rep
#print axioms EAS.Mild.EulerPath.jac_class

