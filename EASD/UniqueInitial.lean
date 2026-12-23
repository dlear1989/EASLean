import EASD.UniqueStep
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

variable {K : ℝ} {ρ r : Pt n → ℝ} {u v : Pt n → Pt n}

theorem PairControl.sub (h : PairControl K ρ u) (g : PairControl K r v) :
    PairControl (K+K) (ρ-r) (u-v) := by
  refine ⟨add_nonneg h.pos h.pos,h.int.sub g.int,
    fun x => (abs_sub _ _).trans (add_le_add (h.rho x) (g.rho x)),?_,
    fun x => (norm_sub_le _ _).trans (add_le_add (h.vel x) (g.vel x)),?_⟩
  · have he := integral_mono (h.int.sub g.int).abs (h.int.abs.add g.int.abs)
      (fun x => abs_sub (ρ x) (r x))
    simp only [Pi.add_apply] at he
    rw [integral_add h.int.abs g.int.abs] at he
    exact he.trans (add_le_add h.mass g.mass)
  · intro x y
    rw [Pi.sub_apply,Pi.sub_apply,sub_sub_sub_comm,add_mul]
    exact (norm_sub_le _ _).trans (add_le_add (h.lip x y) (g.lip x y))

theorem pair_zero (d : ∀ i : ℕ, PairControl (K*(1/2:ℝ)^i) (ρ-r) (u-v)) :
    ρ = r ∧ u = v := by
  have ht : Tendsto (fun i : ℕ => K*(1/2:ℝ)^i) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul K
  constructor
  · funext x
    exact sub_eq_zero.mp (abs_nonpos_iff.mp
      (ge_of_tendsto ht (Eventually.of_forall fun i => (d i).rho x)))
  · funext x
    exact sub_eq_zero.mp (norm_le_zero_iff.mp
      (ge_of_tendsto ht (Eventually.of_forall fun i => (d i).vel x)))

end
end EAS.Mild
#print axioms EAS.Mild.PairControl.sub
#print axioms EAS.Mild.pair_zero

