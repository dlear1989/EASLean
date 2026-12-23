import EASD.UniqueGradMass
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

variable [NeZero n] {σ : ℝ} {Z : StateSpace n (k+1)} (c : EulerPath σ Z T)

theorem EulerPath.rho_bounds (hk : (n : ℝ) < 2 * k) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc (0:ℝ) T, ∀ x,
      |c.rho t x| ≤ B ∧ ‖fderiv ℝ (c.rho t) x‖ ≤ B := by
  obtain ⟨D,hD,hd⟩ := density_gradient_embedding_bound hk
  have hM : 0 ≤ ‖c.W‖ := (norm_nonneg _).trans (c.bound ⟨0,left_mem_Icc.mpr c.positive.le⟩)
  refine ⟨D*‖c.W‖,by positivity,fun t j x => ?_⟩
  let s : Icc (0:ℝ) T := ⟨t,j⟩
  let R := fullR n k (c.W s)
  have he : baseRepresentative R =ᵐ[volume] c.rho t :=
    (mass_base (c.W s).1).symm.trans (c.density s)
  have hb : ‖R‖ ≤ ‖c.W‖ := by
    change ‖densityHGraphCLM (c.W s).1‖ ≤ _
    rw [norm_densityHGraph]
    exact (norm_fst_le _).trans ((norm_fst_le (c.W s)).trans (c.bound s))
  have hl := (hd R).trans (mul_le_mul_of_nonneg_left hb hD)
  constructor
  · rw [← Real.norm_eq_abs]
    have hn : 0 ≤ densityGradientSize hk R := Finset.sum_nonneg fun _ _ => norm_nonneg _
    apply le_trans _ ((le_add_of_nonneg_left hn).trans hl)
    rw [densityBoundedClass_eq_operator]
    exact continuous_class_bound _ (c.spaceR t).continuous
      ((sobolevBoundedBaseCLM_ae _ R).trans he) x
  · apply (PDE.norm_fderiv_le_sum_norm_partialDeriv (c.rho t) x).trans
    apply le_trans _ ((le_add_of_nonneg_right (norm_nonneg _)).trans hl)
    unfold densityGradientSize
    apply Finset.sum_le_sum
    intro i _
    rw [densityGradientClass_eq_operator]
    have hf : baseRepresentative (partialDerivCLM i R) =ᵐ[volume] PDE.partialDeriv i (c.rho t) := by
      rw [baseRepresentative_partialDerivCLM]
      exact first_ae R i (c.spaceR t) he
    exact continuous_class_bound _ ((c.spaceR t).continuous_partialDeriv i)
      ((sobolevBoundedBaseCLM_ae hk _).trans hf) x

end
end EAS.Mild
#print axioms EAS.Mild.EulerPath.rho_bounds

