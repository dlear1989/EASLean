import EASD.LifeDamp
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
include hk
theorem EulerPath.div_bound (ht : t ∈ Icc (0:ℝ) T) (x : Pt n) :
    |PDE.divergence (c.vel t) x| ≤ (n:ℝ)*c.G t := by
  rw [density_divergence_eq_trace _ _ ((c.spaceV t).differentiable (by norm_num) x)]
  have he := (c.jet_le hk t x).1
  unfold EulerPath.uJet at he
  rw [pin_eq c.positive.le ht] at he
  exact (densityTraceCLM_bound _).trans (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _))

theorem EulerPath.rho_exp {B : ℝ} (hB : 0 ≤ B) (hi : ∀ x, c.rho 0 x ≤ B)
    (ht : t ∈ Icc (0:ℝ) T) (x : Pt n) :
    c.rho t x ≤ B*Real.exp ((n:ℝ)*accum c.G t) := by
  obtain ⟨K,hK⟩ := c.regular hk
  have h := hK K le_rfl
  have hg : Continuous (fun z => (n:ℝ)*c.G z) :=
    continuous_const.mul (c.jet_cont hk).1
  have he := damp_transport hg (fun z => mul_nonneg (Nat.cast_nonneg _) (c.jet_pos hk z).1)
    hB c.rc hi (fun a j => (h.pair a j).rho)
    (fun a j => (h.pair a (Ioo_subset_Icc_self j)).vel)
    (fun a j => h.rd a (Ioo_subset_Icc_self j))
    (fun a j => h.toEulerControl.rho_dt j)
    (fun a j y => (abs_le.mp (c.div_bound hk (Ioo_subset_Icc_self j) y)).1) t ht x
  unfold accum at he ⊢
  rw [intervalIntegral.integral_const_mul] at he
  exact he

end
end EAS.Mild
#print axioms EAS.Mild.EulerPath.div_bound
#print axioms EAS.Mild.EulerPath.rho_exp

