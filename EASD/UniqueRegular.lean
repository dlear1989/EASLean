import EASD.UniqueRhoSpace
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

theorem EulerPath.regular (hk : (n : ℝ) < 2 * k) :
    ∃ K : ℝ, ∀ L ≥ K, EulerRegular σ T L c.rho c.vel := by
  obtain ⟨A,hA⟩ := c.vel_bounds hk
  obtain ⟨B,hB,hb⟩ := c.rho_bounds hk
  let K := max (max (A:ℝ) B) (max ((n:ℝ)*‖c.W‖) (max ‖c.W‖ ‖c.W‖))
  refine ⟨K,fun L hL => ?_⟩
  have ha : (A:ℝ) ≤ L := le_trans (by unfold K; exact le_max_of_le_left (le_max_left _ _)) hL
  have hr : B ≤ L := le_trans (by unfold K; exact le_max_of_le_left (le_max_right _ _)) hL
  have hg : (n:ℝ)*‖c.W‖ ≤ L := le_trans
    (by unfold K; exact le_max_of_le_right (le_max_left _ _)) hL
  have hm : max ‖c.W‖ ‖c.W‖ ≤ L :=
    le_trans (by unfold K; exact le_max_of_le_right (le_max_right _ _)) hL
  refine ⟨⟨c.equations,c.rc,c.uc,
    fun t _ => (c.spaceR t).differentiable one_ne_zero,
    fun t _ => (c.spaceV t).differentiable (by norm_num),?_,
    fun t j x => (hb t j x).2.trans hr,
    fun t j => ⟨(c.grad_mass j).1,(c.grad_mass j).2.trans hg⟩,
    fun t j x y => (hA t j x y).2.trans (mul_le_mul_of_nonneg_right ha (norm_nonneg _))⟩,
    c.rateR,fun t _ => c.spaceR t,fun t _ => (c.spaceV t).of_le (by norm_num)⟩
  intro t j
  have hi := density_L1_representative _ _ (c.density ⟨t,j⟩)
  refine ⟨hB.trans hr,hi.1,fun x => (hb t j x).1.trans hr,?_,
    fun x => (c.speed t j x).trans (max_le_iff.mp hm).2,
    fun x y => (hA t j x y).1.trans (mul_le_mul_of_nonneg_right ha (norm_nonneg _))⟩
  exact (c.mass_abs t j).trans (max_le_iff.mp hm).1

end
end EAS.Mild
#print axioms EAS.Mild.EulerPath.regular

