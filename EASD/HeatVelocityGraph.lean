import EASD.HeatWeak
import EASD.HeatDifference
open SobolevSpace.Approximation Filter
open PDE HeatEquation.WholeSpace
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace EAS.MixedSobolev EAS.DataApproximation
open EAS.HomogeneousEmbedding EAS.HomogeneousInterpolation EAS.UniformTime
local notation "Pt" => EAS.MixedSobolev.Point
open scoped ENNReal Sobolev Topology
namespace EAS.Mild
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1500000
variable {n k m : ℕ} {t : ℝ}

theorem heatVelocity_mem (ht : 0 < t) (U : VField n k) :
    heatVelocity n k ht U ∈ graph n (k+1) (Pt n) := by
  apply (mem_graph_iff_weak _).mpr
  intro a
  exact heatCLM_weak ht U.val.1 (U.val.2 a) ((mem_graph_iff_weak U.val).mp U.property a)

def velocityHeat (n k : ℕ) (ht : 0 < t) : VField n k →L[ℝ] VField n k :=
  (heatVelocity n k ht).codRestrict _ (heatVelocity_mem ht)

theorem velocityHeat_norm (n k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {t : ℝ} (ht : 0 < t), ‖velocityHeat n k ht‖ ≤ C := by
  obtain ⟨C,hC,h⟩ := heatVelocityRows_norm n (k+1)
  refine ⟨C,hC,?_⟩
  intro t ht
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro U
  exact ((heatVelocityRows n (k+1) ht).le_opNorm U.val).trans
    (mul_le_mul_of_nonneg_right (h ht) (norm_nonneg _))

theorem velocityHeat_base (ht : 0 < t) (U : VField n k) :
    ⇑(velocityHeat n k ht U).val.1 =ᵐ[volume] gaussianFlow t U.val.1 :=
  heat_ae n ∞ (Pt n) ht U.val.1

variable [NeZero n] {σ : ℝ} (hk0 : 0 < k) (hk : (n : ℝ) < 2 * k)
  (hs : 0 < σ) (hd : σ < n)

def alignmentHeat (hk0 : 0 < k) (hk : (n : ℝ) < 2 * k) (hs : 0 < σ) (hd : σ < n)
    (ht : 0 < t) : DensitySpace n k →L[ℝ] VField n k →L[ℝ] VField n k :=
  @post (DensitySpace n k) (VField n k) (VField n k) (VField n k)
    _ (Submodule.normedSpace (densityGraph n k)) _ _ _ _ _ _
    (velocityHeat n k ht) (forceCLM hk0 hk hs hd)

theorem alignmentHeat_ae (ht : 0 < t) (R : DensitySpace n k) (U : VField n k) :
    ⇑(alignmentHeat hk0 hk hs hd ht R U).val.1 =ᵐ[volume]
      gaussianFlow t (physicalAlignment σ (massClass R) U.val.1) :=
  heatForce_ae hk0 hk hs hd ht R U

theorem alignmentHeat_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {t : ℝ} (ht : 0 < t) (R : DensitySpace n k) (U : VField n k),
      ‖alignmentHeat hk0 hk hs hd ht R U‖ ≤ C * ‖R‖ * ‖U‖ :=
  heatForce_bound hk0 hk hs hd

end
end EAS.Mild
#print axioms EAS.Mild.heatVelocity_mem
#print axioms EAS.Mild.velocityHeat
#print axioms EAS.Mild.velocityHeat_norm
#print axioms EAS.Mild.velocityHeat_base
#print axioms EAS.Mild.alignmentHeat
#print axioms EAS.Mild.alignmentHeat_ae
#print axioms EAS.Mild.alignmentHeat_bound