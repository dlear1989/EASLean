import EASD.LifeLipschitz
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

def EulerPath.jSource (t : ℝ) :=
  (n:ℝ)*c.J t*c.G t + ‖massClass Z.1‖*((n:ℝ)*c.H t)

include hk hs hd
theorem EulerPath.dq_transport (hp : NonnegativeData Z) (i : Fin n) {h : ℝ} (hh : 0 < h) :
    TimeTransport T (fun t => spatialDQ i h (c.R t))
      (fun t => spatialDQ i h (driftR (c.R t) (c.V t))) c.V
      ‖Z.2.val.1‖ c.J (fun t => (n:ℝ)*c.G t) c.jSource := by
  refine ⟨dq_cont c.positive.le c.rc i h,dq_cont c.positive.le c.rateR i h,
    fun t => spatialDQ_reg i h (c.spaceR _),fun t => (c.spaceV _).of_le (by norm_num),
    fun _ j => c.dq_dt i h j,?_,?_,?_,?_⟩
  · intro t
    exact (c.basic_bounds hk hs hd hp _ (projIcc 0 T c.positive.le t).property).2
  · intro t x
    rw [density_divergence_eq_trace (c.V t) x ((c.spaceV _).differentiable (by norm_num) x),
      Real.norm_eq_abs]
    exact (densityTraceCLM_bound _).trans (mul_le_mul_of_nonneg_left
      (c.jet_le hk t x).1 (Nat.cast_nonneg _))
  · intro t
    have hr := density_L1_representative _ _ (c.diff_ae i h t)
    exact ⟨hr.1,hr.2.le.trans (c.diff_bound i hh.ne' t)⟩
  · intro t
    let a := projIcc 0 T c.positive.le t
    have hr := density_L1_representative _ _ (c.density a)
    have hm : Integrable (c.R t) ∧ (∫ x, ‖c.R t x‖) ≤ ‖massClass Z.1‖ :=
      ⟨hr.1,(hr.2.trans (c.propagate hk hs hd hp a).2.1).le⟩
    let D := fun j x => ‖PDE.partialDeriv j (c.R t) x‖
    let F := fun x => (∑ j, D j x)*c.G t + ‖c.R t x‖*((n:ℝ)*c.H t)
    have hD (j) : Integrable (D j) := (c.grad_bound t j).1
    have hj : Integrable (fun x => ∑ j, D j x) :=
      integrable_finsetSum Finset.univ (fun j _ => hD j)
    have hF : Integrable F :=
      (hj.mul_const _).add (hm.1.norm.mul_const _)
    let y := coordinateStep i h
    have ht := (measurePreserving_add_right (volume : Measure (Pt n)) y).integrable_comp_of_integrable hF
    refine ⟨fun x => F (x+y),ht,?_,?_⟩
    · rw [integral_add_right_eq_self F y]
      unfold F EulerPath.jSource
      rw [integral_add (hj.mul_const _) (hm.1.norm.mul_const _),integral_mul_const,
        integral_mul_const,integral_finsetSum Finset.univ (fun j _ => hD j)]
      have hx : (∑ j, ∫ x, D j x) ≤ n*c.J t := by
        simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
          Finset.sum_le_sum (s:=Finset.univ) (fun j _ => (c.grad_bound t j).2)
      exact add_le_add (mul_le_mul_of_nonneg_right hx (c.jet_pos hk t).1)
        (mul_le_mul_of_nonneg_right hm.2 (mul_nonneg (Nat.cast_nonneg _) (c.jet_pos hk t).2))
    · intro x
      rw [spatialDQ_transport i h (show ContDiff ℝ 1 (c.R t) from c.spaceR _) (c.V t) x,
        add_sub_cancel_left]
      apply (sourceDQ_le i hh (c.R t) (c.V_lip hk t) (c.div_lip hk t) x).trans
      exact add_le_add (mul_le_mul_of_nonneg_right
        (PDE.norm_fderiv_le_sum_norm_partialDeriv (c.R t) (x+y)) (c.jet_pos hk t).1) le_rfl

end
end EAS.Mild
#print axioms EAS.Mild.EulerPath.dq_transport

