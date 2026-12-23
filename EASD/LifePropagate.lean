import EASD.LifeStep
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
theorem EulerPath.propagate (c : EulerPath σ Z T) (hp : NonnegativeData Z)
    (t : Icc (0:ℝ) T) :
    NonnegativeData (c.W t) ∧ ‖massClass (c.W t).1‖ = ‖massClass Z.1‖ ∧
      ‖(c.W t).2.val.1‖ ≤ ‖Z.2.val.1‖ := by
  obtain ⟨A,hA,hb⟩ := c.size_bound
  obtain ⟨τ,hτ,h⟩ := local_classical_uniform hk hs hd A hA
  let P := fun r => NonnegativeData (c.atTime r) ∧
    ‖massClass (c.atTime r).1‖ = ‖massClass Z.1‖ ∧
      ‖(c.atTime r).2.val.1‖ ≤ ‖Z.2.val.1‖
  have h0 : P 0 := by
    unfold P
    rw [c.atTime_eq (left_mem_Icc.mpr c.positive.le),c.initial]
    exact ⟨hp,rfl,le_rfl⟩
  have step (a z : ℝ) (ha : 0 ≤ a) (haz : a < z) (hz : z ≤ T)
      (hm : τ⁻¹*(z-a) ≤ 1/2) (hi : P a) : P z := by
    have ja : a ∈ Icc (0:ℝ) T := ⟨ha,haz.le.trans hz⟩
    have jz : z ∈ Icc (0:ℝ) T := ⟨ha.trans haz.le,hz⟩
    unfold P at hi ⊢
    rw [c.atTime_eq ja] at hi
    rw [c.atTime_eq jz]
    obtain ⟨S,hS,⟨b⟩⟩ := h _ hi.1 (hb ⟨a,ja⟩)
    have hj : z-a ∈ Icc (0:ℝ) S := by
      rw [inv_mul_le_iff₀ hτ] at hm
      exact ⟨sub_nonneg.mpr haz.le,by linarith⟩
    rw [(c.restart_eq hk hs hd ⟨a,ja⟩ ⟨z,jz⟩ b hj).1]
    exact ⟨b.restart_data _,(b.mass_norm_eq _).trans hi.2.1,
      (sup_rep_bound _ (b.velocity _) (norm_nonneg _) (b.speed _ hj)).trans hi.2.2⟩
  have he := short_to_global _ T step h0 t t.property
  unfold P at he
  rw [c.atTime_eq t.property] at he
  exact he

end
end EAS.Mild
#print axioms EAS.Mild.EulerPath.propagate

