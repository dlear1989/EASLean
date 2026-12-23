import EASD.HeatFluxRow
import EASD.MildForceOperator
open SobolevSpace.Approximation Filter
open PDE HeatEquation.WholeSpace
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace EAS.MixedSobolev EAS.DataApproximation
open EAS.HomogeneousEmbedding EAS.HomogeneousInterpolation EAS.UniformTime
local notation "Pt" => EAS.MixedSobolev.Point
open scoped ENNReal Sobolev Topology
namespace EAS.Mild
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 500000
variable {n k m : ℕ} {t : ℝ}

/-- Heat on the ambient product. Preservation of the weak derivative
constraints is a separate statement. -/
def heatVelocityRows (n k : ℕ) (ht : 0 < t) :
    Ambient n k (Pt n) →L[ℝ] Ambient n k (Pt n) :=
  ((heatCLM n ∞ (Pt n) ht).comp (ContinuousLinearMap.fst ℝ _ _)).prod
    (ContinuousLinearMap.pi fun a =>
      (heatCLM n 2 (Pt n) ht).comp ((ContinuousLinearMap.proj a).comp
        (ContinuousLinearMap.snd ℝ _ _)))

theorem heatVelocityRows_norm (n k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {t : ℝ} (ht : 0 < t), ‖heatVelocityRows n k ht‖ ≤ C := by
  obtain ⟨A,hA,ha⟩ := heat_norm n ∞ (Pt n)
  obtain ⟨B,hB,hb⟩ := heat_norm n 2 (Pt n)
  refine ⟨max A B, le_max_of_le_left hA, ?_⟩
  intro t ht
  apply ContinuousLinearMap.opNorm_le_bound _ (le_max_of_le_left hA)
  intro U
  rw [Prod.norm_def]
  apply max_le
  · exact ((heatCLM n ∞ (Pt n) ht).le_opNorm U.1).trans
      (mul_le_mul ((ha ht).trans (le_max_left _ _)) (norm_fst_le U)
        (norm_nonneg _) (le_max_of_le_left hA))
  · apply (pi_norm_le_iff_of_nonneg (mul_nonneg (le_max_of_le_left hA) (norm_nonneg U))).mpr
    intro a
    exact ((heatCLM n 2 (Pt n) ht).le_opNorm (U.2 a)).trans
      (mul_le_mul ((hb ht).trans (le_max_right _ _)) ((norm_le_pi_norm U.2 a).trans (norm_snd_le U))
        (norm_nonneg _) (le_max_of_le_left hA))

def heatVelocity (n k : ℕ) (ht : 0 < t) :
    VField n k →L[ℝ] Ambient n (k+1) (Pt n) :=
  (heatVelocityRows n (k+1) ht).comp (graph n (k+1) (Pt n)).subtypeL

theorem heatVelocity_top (ht : 0 < t) (U : VField n k) (a : Fin (k+1) → Fin n) :
    ⇑((heatVelocity n k ht U).2 a) =ᵐ[volume] gaussianFlow t (U.val.2 a) :=
  heat_ae n 2 (Pt n) ht (U.val.2 a)

end
end EAS.Mild
#print axioms EAS.Mild.heatVelocityRows
#print axioms EAS.Mild.heatVelocityRows_norm
#print axioms EAS.Mild.heatVelocity
#print axioms EAS.Mild.heatVelocity_top