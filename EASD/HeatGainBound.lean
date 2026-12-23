import EASD.HeatGain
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

theorem gainHeat_bound (n k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {t : ℝ} (ht : 0 < t) (U : LowerField n k),
      ‖gainHeat n k ht U‖ ≤ C * (1 + t ^ (-(1/2 : ℝ))) * ‖U‖ := by
  obtain ⟨A,hA,ha⟩ := heat_norm n ∞ (Pt n)
  obtain ⟨B,hB,hb⟩ := heatPartial_norm 2 (Pt n) n
  refine ⟨A+B,add_nonneg hA hB,?_⟩
  intro t ht U
  have hp : 0 ≤ t ^ (-(1/2 : ℝ)) := by positivity
  have h1 : A ≤ (A+B) * (1 + t ^ (-(1/2 : ℝ))) := by
    nlinarith only [hB, mul_nonneg (add_nonneg hA hB) hp]
  have h2 : B * t ^ (-(1/2 : ℝ)) ≤ (A+B) * (1 + t ^ (-(1/2 : ℝ))) := by
    nlinarith only [hA,hB,mul_nonneg hA hp]
  change ‖gainRows n k ht U.val‖ ≤ _
  rw [Prod.norm_def]
  apply max_le
  · exact ((heatCLM n ∞ (Pt n) ht).le_opNorm U.val.1).trans
      (mul_le_mul ((ha ht).trans h1) (norm_fst_le U.val) (norm_nonneg _) (hA.trans h1))
  · apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro a
    let b := fun j : Fin k => a j.succ
    exact ((heatPartial 2 (Pt n) ht (a 0)).le_opNorm (U.val.2 b)).trans
      (mul_le_mul ((hb ht (a 0)).trans h2) ((norm_le_pi_norm U.val.2 b).trans (norm_snd_le U.val))
        (norm_nonneg _) (hA.trans h1))

variable [NeZero n] (hk : (n : ℝ) < 2 * k)
include hk in
theorem lowerHeat_continuous :
    Continuous (fun z : PosTime × LowerField n k => heatCLM n ∞ (Pt n) z.1.property z.2.val.1) := by
  obtain ⟨C,hC,h⟩ := heat_norm n ∞ (Pt n)
  refine continuous_prod_of_dense_continuous_lipschitzWith' _ ⟨C,hC⟩ dense_univ ?_ ?_
  · intro t
    let L := (heatCLM n ∞ (Pt n) t.property).comp ((ContinuousLinearMap.fst ℝ _ _).comp
      (graph n k (Pt n)).subtypeL)
    apply ContinuousLinearMap.lipschitzWith_of_opNorm_le (f := L)
    apply L.opNorm_le_bound hC
    intro U
    exact ((heatCLM n ∞ (Pt n) t.property).le_opNorm U.val.1).trans
      (mul_le_mul (h t.property) (norm_fst_le U.val) (norm_nonneg _) hC)
  · intro U _
    obtain ⟨b,hb,_,he⟩ := velocity_regular_representative (r := 0)
      (by simpa using hk : (n : ℝ) < 2 * ((k : ℝ) - (0 : ℕ))) U
    have hc := (heatPath_continuous (uniform_translation _ b hb he)).comp
      (continuous_subtype_val (p := fun t : ℝ => t ∈ PosTime))
    apply hc.congr
    intro t
    exact dite_eq_left (show 0 < t.val from t.property)

include hk in
theorem gainHeat_continuous :
    Continuous (fun z : PosTime × LowerField n k => gainHeat n k z.1.property z.2) := by
  apply continuous_induced_rng.mpr
  apply (lowerHeat_continuous hk).prodMk
  apply continuous_pi
  intro a
  let L : LowerField n k →L[ℝ] HeatLp n 2 (Pt n) :=
    (ContinuousLinearMap.proj (fun j : Fin k => a j.succ)).comp
      ((ContinuousLinearMap.snd ℝ _ _).comp (graph n k (Pt n)).subtypeL)
  have hc := (partial_continuous (F := Pt n) (p := 2) (by norm_num) (a 0)).comp
    (continuous_fst.prodMk (L.continuous.comp continuous_snd))
  exact hc

end
end EAS.Mild
#print axioms EAS.Mild.gainHeat_bound
#print axioms EAS.Mild.lowerHeat_continuous
#print axioms EAS.Mild.gainHeat_continuous