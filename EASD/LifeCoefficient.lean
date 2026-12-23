import EASD.LifeWeakJac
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

theorem EulerPath.grad_coeff (a : Icc (0:ℝ) T) :
    densityGradientSize hk (densityHGraphCLM (c.W a).1) ≤ n*c.P a := by
  let R := densityHGraphCLM (c.W a).1
  have he : baseRepresentative R =ᵐ[volume] c.rho a :=
    (mass_base (c.W a).1).symm.trans (c.density a)
  have hb (i : Fin n) : ‖sobolevBoundedBaseCLM hk (partialDerivCLM i R)‖ ≤ c.P a := by
    have hf : baseRepresentative (partialDerivCLM i R) =ᵐ[volume] PDE.partialDeriv i (c.rho a) := by
      rw [baseRepresentative_partialDerivCLM]
      exact first_ae R i (c.spaceR a) he
    apply scalar_sup_rep _ ((sobolevBoundedBaseCLM_ae hk _).trans hf) (c.P_pos hk a)
    intro x
    have hh := c.P_le hk a x
    unfold EulerPath.R at hh
    rw [pin_eq c.positive.le a.property] at hh
    exact (PDE.norm_partialDeriv_le_norm_fderiv _ _ _).trans hh
  unfold densityGradientSize
  simp only [densityGradientClass_eq_operator]
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
    Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hb i)

theorem EulerPath.rho_coeff (a : Icc (0:ℝ) T) {M : ℝ} (hM : 0 ≤ M)
    (hr : ∀ x, |c.rho a x| ≤ M) :
    ‖densityBoundedClass (orderBound hk) (densityHGraphCLM (c.W a).1)‖ ≤ M :=
  scalar_sup_rep _ ((densityBoundedClass_ae _ _).symm.trans
    ((mass_base (c.W a).1).symm.trans (c.density a))) hM hr

include hs hd in
theorem finite_integral_coeff (hL : IsLUB (lifetimes σ Z) L)
    (hp : NonnegativeData Z) (hi : IntegrableOn (lifeG σ Z) (Ico 0 L)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {T : ℝ} (c : EulerPath σ Z T), ∀ a,
      coefficientSize hk (c.W a) ≤ B := by
  obtain ⟨A,hA,h⟩ := finite_integral_low hk hs hd hL hp hi
  obtain ⟨M,hM,hr⟩ := finite_integral_density hk hs hd hL hp hi
  let m := ‖massClass Z.1‖
  let V := ‖Z.2.val.1‖
  have hm : 0 ≤ m := norm_nonneg _
  have hv : 0 ≤ V := norm_nonneg _
  refine ⟨n*(n*(2*V+A))+n*A+M+m+m*V+V+(m+n*A),by positivity,?_⟩
  intro T b a
  obtain ⟨_,he,hu⟩ := b.propagate hk hs hd hp a
  have hp' := b.P_pos hk a
  have hh := (b.jet_pos hk a).2
  have hj := b.J_pos a
  have ha := h b a a.property
  have hn := Nat.cast_nonneg (α:=ℝ) n
  have hb : b.G a ≤ 2*V+A := (b.G_bound hk hs hd hp a).trans
    (add_le_add le_rfl (by linarith))
  unfold coefficientSize
  rw [he]
  refine add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
    (add_le_add ?_ ?_) (b.rho_coeff hk a hM (hr b a a.property))) le_rfl)
    (mul_le_mul_of_nonneg_left hu hm)) hu) ?_
  · exact (b.jac_class hk a).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb hn) hn)
  · exact (b.grad_coeff hk a).trans (mul_le_mul_of_nonneg_left (by linarith) hn)
  · apply (w11_le _).trans
    rw [he]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      ((b.grad_class_bound a).trans (by linarith)) hn)

end
end EAS.Mild
#print axioms EAS.Mild.EulerPath.grad_coeff
#print axioms EAS.Mild.EulerPath.rho_coeff
#print axioms EAS.Mild.finite_integral_coeff

