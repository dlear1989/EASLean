import EASD.HighForce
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
theorem velocity_high_source {L : ℝ} (hl : 0 ≤ L) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ Y : StateSpace n (k+1), coefficientSize hk Y ≤ L →
      ∀ i : VelocityIndex n (k+1),
        ‖velocityRowSource (Nat.succ_pos k) (orderBound hk) Y.2
          (forceCLM (Nat.succ_pos k) (orderBound hk) hs hd Y.1 Y.2) i‖ ≤ B * highSize Y := by
  obtain ⟨C,hC,hc⟩ := weak_velocity_commutator_energy (Nat.succ_pos k) (orderBound hk)
  obtain ⟨D,hD,hh⟩ := force_high_rate hk hs hd
  let M := multiplicityBound n k
  have hm : 0 ≤ M := by unfold M multiplicityBound; positivity
  refine ⟨D*(3*L*M)+C*L*M,by positivity,fun Y h i => ?_⟩
  let F := forceCLM (Nat.succ_pos k) (orderBound hk) hs hd Y.1 Y.2
  have ht := (high_majorants Y).2.1
  obtain ⟨hj,_,_,_,_⟩ := low_bounds hk Y h
  have hj' : weakJacobianSize (orderBound hk) Y.2 ≤ L :=
    (le_add_of_le_of_nonneg (le_add_of_nonneg_right (norm_nonneg _)) (norm_nonneg _)).trans hj
  apply (velocityRow_le _ _).trans
  apply (norm_sub_le _ _).trans
  rw [add_mul]
  apply add_le_add
  · exact (topWordEnergy_coordinate_bound F i.1).trans ((hh Y).trans
      ((mul_le_mul_of_nonneg_left (high_rates hk Y hl h).2 hD).trans
        (le_of_eq (by unfold M; ring))))
  · apply (Finset.single_le_sum (f:=fun a =>
      ‖vectorWeakTransportRemainder (Nat.succ_pos k) (orderBound hk) a Y.2 Y.2‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ i.1)).trans
    exact (hc Y.2).trans ((mul_le_mul (mul_le_mul_of_nonneg_left hj' hC) ht
      (Real.sqrt_nonneg _) (by positivity)).trans (le_of_eq (by unfold M; ring)))

end
end EAS.Mild
#print axioms EAS.Mild.velocity_high_source

