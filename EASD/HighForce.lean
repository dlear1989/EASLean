import EASD.LifeVelocityLocal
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

open SobolevSpace.VectorValued
include hk hs hd
theorem force_high_rate :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Y : StateSpace n (k+1),
      topWordEnergy (forceCLM (Nat.succ_pos k) (orderBound hk) hs hd Y.1 Y.2) ≤
      C * manuscriptVelocityRate (orderBound hk) Y.2 (densityHGraphCLM Y.1) (massClass Y.1) := by
  obtain ⟨C,hC,h⟩ := alignment_high_sobolev (Nat.succ_pos k) (orderBound hk) hs hd
  refine ⟨C,hC,fun Y => ?_⟩
  let R := densityHGraphCLM Y.1
  let U := Y.2
  have hr : ⇑(massClass Y.1) =ᵐ[volume] baseRepresentative R := mass_base Y.1
  have hi := density_L1_representative _ _ hr
  obtain ⟨ρ,u,F,hρ,_,hu,_,hf,ht⟩ := h U R hi.1
  have he : forceCLM (Nat.succ_pos k) (orderBound hk) hs hd Y.1 Y.2 = F := by
    apply velocity_ext
    apply Lp.ext
    exact (forceCLM_ae _ _ _ _ _ _).trans
      ((physicalAlignment_congr (hr.trans hρ) hu).trans hf.symm)
  rw [he]
  apply ht.trans
  apply mul_le_mul_of_nonneg_left _ hC
  have hm : manuscriptVelocityRate (orderBound hk) U R (massClass Y.1) =
      weakJacobianSize (orderBound hk) U * topWordEnergy U + alignmentRate (orderBound hk) U R := by
    unfold manuscriptVelocityRate alignmentRate nearDataRate farDataRate
    rw [hi.2]
    ring
  rw [hm]
  exact le_add_of_nonneg_left (mul_nonneg (weakJacobianSize_nonneg _ _) (Real.sqrt_nonneg _))

end
end EAS.Mild
#print axioms EAS.Mild.force_high_rate

