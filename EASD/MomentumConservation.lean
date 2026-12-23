import EASD.BalanceRestart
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

omit [NeZero n] in
theorem EulerPath.momentum_int (c : EulerPath σ Z T) (j : t ∈ Icc (0:ℝ) T) :
    Integrable (fun x => c.rho t x • c.vel t x) := by
  have hi : Integrable (c.rho t) := (density_L1_representative _ _ (c.density ⟨t,j⟩)).1
  apply (hi.norm.mul_const ‖c.W‖).mono'
  · exact ((c.spaceR t).continuous.smul (c.spaceV t).continuous).aestronglyMeasurable
  filter_upwards with x
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (c.speed t j x) (norm_nonneg _)

include hk hs hd
theorem EulerPath.momentum (c : EulerPath σ Z T) (hp : NonnegativeData Z)
    (j : t ∈ Icc (0:ℝ) T) :
    (∫ x, c.rho t x • c.vel t x) = ∫ x, c.rho 0 x • c.vel 0 x := by
  ext i
  let l : Pt n →L[ℝ] ℝ := EuclideanSpace.proj i
  change l _ = l _
  rw [← l.integral_comp_comm (c.momentum_int j),
    ← l.integral_comp_comm (c.momentum_int (left_mem_Icc.mpr c.positive.le))]
  simp only [map_smul,smul_eq_mul]
  refine c.classical_induction hk hs hd hp
    (fun _ r v => (∫ x, r x * l (v x)) = ∫ x, c.rho 0 x * l (c.vel 0 x)) rfl ?_ j
  intro a S b hi r hr
  exact (b.momentum_scalar hk hs hd l hr).trans hi

end
end EAS.Mild
#print axioms EAS.Mild.EulerPath.momentum_int
#print axioms EAS.Mild.EulerPath.momentum

