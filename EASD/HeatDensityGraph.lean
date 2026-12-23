import EASD.HeatSobolev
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
set_option maxHeartbeats 650000
variable {n k m : ℕ} {t : ℝ}

def densityHeatPair (n k : ℕ) (ht : 0 < t) :
    DensityAmbient n k →L[ℝ] DensityAmbient n k :=
  (sobolevHeat n k 2 ℝ ht).prodMap (sobolevHeat n 1 1 ℝ ht)

theorem densityHeat_mem (ht : 0 < t) (R : DensitySpace n k) :
    densityHeatPair n k ht R.val ∈ densityGraph n k := by
  apply (mem_densityGraph_iff_ae _).mpr
  simp only [domainMeasure,TopologicalSpace.Opens.coe_top,Measure.restrict_univ]
  have h : (R.val.1.val (baseIndex n k) : Pt n → ℝ) =ᵐ[volume]
      R.val.2.val (baseIndex n 1) := by
    have hh := (mem_densityGraph_iff_ae R.val).mp R.property
    simp only [domainMeasure,TopologicalSpace.Opens.coe_top,Measure.restrict_univ] at hh
    exact hh
  have he := sobolevHeat_ae ht R.val.1 (baseIndex n k)
  rw [heat_congr ht h] at he
  exact he.trans (sobolevHeat_ae ht R.val.2 (baseIndex n 1)).symm

def densityHeat (n k : ℕ) (ht : 0 < t) :
    DensitySpace n k →L[ℝ] DensitySpace n k :=
  ((densityHeatPair n k ht).comp (densityGraph n k).subtypeL).codRestrict _ (densityHeat_mem ht)

theorem densityHeat_base (ht : 0 < t) (R : DensitySpace n k) :
    ⇑(massClass (densityHeat n k ht R)) =ᵐ[volume] gaussianFlow t (massClass R) := by
  rw [heat_congr ht (massClass_ae R)]
  exact (massClass_ae _).trans (sobolevHeat_ae ht R.val.2 (baseIndex n 1))

set_option synthInstance.maxHeartbeats 130000 in
theorem densityHeat_norm (n k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {t : ℝ} (ht : 0 < t), ‖densityHeat n k ht‖ ≤ C := by
  obtain ⟨A,hA,ha⟩ := sobolevHeat_norm n k 2 ℝ
  obtain ⟨B,hB,hb⟩ := sobolevHeat_norm n 1 1 ℝ
  refine ⟨max A B, le_max_of_le_left hA, ?_⟩
  intro t ht
  apply @ContinuousLinearMap.opNorm_le_bound ℝ ℝ (DensitySpace n k) (DensitySpace n k) _ _ _ _
    (Submodule.normedSpace (densityGraph n k)) (Submodule.normedSpace (densityGraph n k)) _
    (densityHeat n k ht) _ (le_max_of_le_left hA)
  intro R
  change ‖densityHeatPair n k ht R.val‖ ≤ _
  rw [Prod.norm_def]
  apply max_le
  · exact ((sobolevHeat n k 2 ℝ ht).le_opNorm R.val.1).trans
      (mul_le_mul ((ha ht).trans (le_max_left _ _)) (norm_fst_le R.val)
        (norm_nonneg _) (le_max_of_le_left hA))
  · exact ((sobolevHeat n 1 1 ℝ ht).le_opNorm R.val.2).trans
      (mul_le_mul ((hb ht).trans (le_max_right _ _)) (norm_snd_le R.val)
        (norm_nonneg _) (le_max_of_le_left hA))

end
end EAS.Mild
#print axioms EAS.Mild.densityHeatPair
#print axioms EAS.Mild.densityHeat_mem
#print axioms EAS.Mild.densityHeat
#print axioms EAS.Mild.densityHeat_base
#print axioms EAS.Mild.densityHeat_norm