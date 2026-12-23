import EASD.BalanceFormula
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

include hk hs hd
theorem ClassicalEuler.momentum_scalar (c : ClassicalEuler σ Z T) (l : Pt n →L[ℝ] ℝ)
    (j : t ∈ Icc (0:ℝ) T) :
    (∫ x, c.rho t x * l (c.vel t x)) = ∫ x, c.rho 0 x * l (c.vel 0 x) := by
  obtain ⟨M,_,hm⟩ := c.asPath.rho_bounds hk
  let V := ‖Z.2.val.1‖
  let A := fun s => physicalAlignment σ (c.rho s) (c.vel s)
  let B := M * (∫ z : Pt n, nearKernel σ z) + ‖massClass Z.1‖
  have hr (s) (a : s ∈ Icc (0:ℝ) T) (x) : |c.rho s x| ≤ M := (hm s a x).1
  have hi (s) (a : s ∈ Icc (0:ℝ) T) : Integrable (c.rho s) :=
    (density_L1_representative _ _ (c.density ⟨s,a⟩)).1
  have hc (s) (a : s ∈ Icc (0:ℝ) T) : (∫ x, c.rho s x * l (A s x)) = 0 := by
    obtain ⟨h,h'⟩ := alignment_cancel hs hd (hi s a) (hr s a)
      (c.spaceR s).continuous (c.spaceV s).continuous (c.speed s a)
    simpa only [A,map_smul,smul_eq_mul,h',map_zero] using l.integral_comp_comm h
  apply sub_eq_zero.mp
  refine Eq.trans (c.weight_balance (f:=fun s x => l (c.vel s x))
    (D:=fun s x => l (velRate σ c.rho c.vel s x)) (g:=fun s x => l (A s x))
    (M:=‖l‖ * V) (B:=‖l‖ * (B * (2*V))) (l.continuous.comp c.asPath.uc)
    (l.continuous.comp c.rateV) ?_ ?_ j).symm ?_
  · intro s a x
    exact l.hasFDerivAt.comp_hasDerivAt s ((c.equations.velocity s (Ioo_subset_Icc_self a) x).hasDerivAt
      (Icc_mem_nhds a.1 a.2))
  · intro s a
    refine ⟨l.contDiff.comp ((c.spaceV s).of_le (by norm_num)),fun x =>
      (l.le_opNorm _).trans (mul_le_mul_of_nonneg_left (c.speed s a x) (norm_nonneg _)),?_,?_⟩
    · intro x
      have h := (l.hasFDerivAt.comp x ((c.spaceV s).differentiable (by norm_num) x).hasFDerivAt).fderiv
      rw [show (fun y => l (c.vel s y)) = l ∘ c.vel s from rfl,h]
      simp [velRate,A]
    · intro x
      have h := (alignment_zero hs hd (hi s a) (hr s a)
        (c.spaceV s).continuous (c.speed s a) x).2
      rw [show (fun y => |c.rho s y|) = c.rho s from funext fun y =>
        abs_of_nonneg (c.sign s a y),c.mass s a] at h
      exact (l.le_opNorm _).trans (mul_le_mul_of_nonneg_left h (norm_nonneg _))
  · refine (integral_congr_ae (g:=fun _ => (0:ℝ)) ?_).trans (integral_zero _ _)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s a
    exact hc s ⟨a.1.le,a.2.trans j.2⟩

end
end EAS.Mild
#print axioms EAS.Mild.ClassicalEuler.momentum_scalar

