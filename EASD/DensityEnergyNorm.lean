import EASD.RegularizedDensityEquation

open MeasureTheory SobolevSpace SobolevSpace.GraphSpace EAS.MixedSobolev EAS.DataApproximation
open EAS.HomogeneousInterpolation
open scoped ENNReal Sobolev

namespace EAS.HomogeneousEmbedding
noncomputable section

/-- One ordered representative of each symmetric Sobolev index. -/
def densityIndexJet {n m : ℕ} (a : DerivIndex n m) : JetIndex n m :=
  ⟨a.1, fun i => a.toList.get ⟨i.val, by simpa only [DerivIndex.toList_length] using i.isLt⟩⟩

@[simp] theorem jetWord_densityIndexJet {n m : ℕ} (a : DerivIndex n m) :
    jetWord (densityIndexJet a) = a.toList := by
  simp only [jetWord, densityIndexJet]
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp

/-- Choosing one word for each symmetric index is injective. -/
theorem densityIndexJet_injective {n m : ℕ} : Function.Injective (densityIndexJet (n := n) (m := m)) := by
  intro a b hab
  have hw := congrArg jetWord hab
  simp only [jetWord_densityIndexJet] at hw
  apply DerivIndex.ext
  exact hw

/-- The ordered-word energy dominates the exact canonical Hm graph norm.
Repeated mixed derivatives therefore do not weaken the manuscript estimate. -/
theorem norm_sq_le_densityJetEnergy {n m : ℕ} (R : W^{m,2}(ℝ^n)) :
    ‖R‖ ^ 2 ≤ densityJetEnergy R := by
  have hn : ‖R‖ ^ 2 = ∑ a : DerivIndex n m, ‖R.val a‖ ^ 2 := by
    change ‖R.val‖ ^ 2 = _
    exact PiLp.norm_sq_eq_of_L2 _ _
  rw [hn]
  unfold densityJetEnergy
  apply Finset.sum_le_sum_of_injOn densityIndexJet
    densityIndexJet_injective.injOn (Finset.subset_univ _)
  · intro a _
    rw [jetWord_densityIndexJet]
    change ‖R.val a‖ ^ 2 ≤ ‖wholeSpaceRowCLM 2 (wordCoordinateCLM m a.toList R)‖ ^ 2
    rw [wordCoordinateCLM_of_le a.toList a.toList_length_le, wkpCoordinateCLM_apply, derivIndexOfList_toList]
    rw [wholeSpaceRowCLM_eq_equiv, wholeSpaceL2Equiv.norm_map]
  · intro a _ _
    exact sq_nonneg _

/-- The converse comparison has an explicit finite multiplicity constant. -/
theorem densityJetEnergy_le_card_mul_norm_sq {n m : ℕ} (R : W^{m,2}(ℝ^n)) :
    densityJetEnergy R ≤ (Fintype.card (JetIndex n m) : ℝ) * ‖R‖ ^ 2 := by
  have hr (a : JetIndex n m) : ‖sobolevWordVolumeCLM (jetWord a) R‖ ≤ ‖R‖ := by
    change ‖wholeSpaceRowCLM 2 (wordCoordinateCLM m (jetWord a) R)‖ ≤ _
    rw [wholeSpaceRowCLM_eq_equiv, wholeSpaceL2Equiv.norm_map]
    exact norm_wordCoordinateCLM_le _ _
  calc
    _ ≤ ∑ _a : JetIndex n m, ‖R‖ ^ 2 :=
      Finset.sum_le_sum (fun a _ => pow_le_pow_left₀ (norm_nonneg _) (hr a) 2)
    _ = _ := by simp

/-- Energy of the actual regularized rows equals the ordered Hm energy of
its restriction, with equality of norms under the whole-space isometry. -/
theorem regularizedDensityEnergy_eq {n m : ℕ} (R : W^{m+2,2}(ℝ^n)) :
    (∑ a : JetIndex n m, ‖regularizedDensityBaseCLM a R‖ ^ 2) =
      densityJetEnergy (lowerOrderCLM (by omega : m ≤ m+2) R) := by
  apply Finset.sum_congr rfl
  intro a _
  have he := congrArg (wholeSpaceRowCLM 2) (regularizedDensityRow_base a R)
  change wholeSpaceRowCLM 2 (regularizedDensityBaseCLM a R) = _ at he
  change ‖regularizedDensityBaseCLM a R‖ ^ 2 = ‖wholeSpaceRowCLM 2 (wordCoordinateCLM m (jetWord a) (lowerOrderCLM (by omega : m ≤ m+2) R))‖ ^ 2
  rw [← he, wholeSpaceRowCLM_eq_equiv, wholeSpaceL2Equiv.norm_map]

end
end EAS.HomogeneousEmbedding

#print axioms EAS.HomogeneousEmbedding.jetWord_densityIndexJet
#print axioms EAS.HomogeneousEmbedding.densityIndexJet_injective
#print axioms EAS.HomogeneousEmbedding.norm_sq_le_densityJetEnergy
#print axioms EAS.HomogeneousEmbedding.densityJetEnergy_le_card_mul_norm_sq
#print axioms EAS.HomogeneousEmbedding.regularizedDensityEnergy_eq
