import EASD.RealLowCutoffGradient
import EASD.TransportSplits

open MeasureTheory FourierTransform SobolevSpace EAS.MixedSobolev
open scoped ENNReal Convolution SchwartzMap

namespace EAS.HomogeneousEmbedding
noncomputable section

/-- Any positive derivative word of the physical real cutoff is bounded by
the original bounded weak gradient. The constant is uniform in the word of
a fixed order, the field, and space. -/
theorem realLowCutoff_positive_word_bound {n : ℕ} (χ : 𝓢(Point n, ℂ)) (r : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : Lp ℂ ∞ (volume : Measure (Point n)))
      (g : Fin n → Lp ℂ ∞ (volume : Measure (Point n))),
      (∀ i, SobolevSpace.VectorValued.HasWeakDerivativeOn ⊤ [i] u (g i)) →
      ∀ (β : List (Fin n)), β.length = r + 1 → ∀ x,
        ‖PDE.iteratedPartialDeriv β (realLowCutoff χ u) x‖ ≤ C * ∑ i : Fin n, ‖g i‖ := by
  obtain ⟨C, hC, hbound⟩ := realLowCutoff_gradient_word_bound (n := n) χ r
  refine ⟨C, hC, fun u g hg β hβ x => ?_⟩
  cases β with
  | nil => simp at hβ
  | cons i α =>
    have hp : (i :: α).Perm (α ++ [i]) := by
      simpa only [List.singleton_append] using (List.perm_append_comm (l₁ := [i]) (l₂ := α))
    rw [congrFun (iteratedPartialDeriv_congr_perm_smooth (realLowCutoff_smooth χ u) hp) x,
      PDE.iteratedPartialDeriv_append_single]
    apply (hbound u (g i) i (hg i) α (by simpa using hβ) x).trans
    apply mul_le_mul_of_nonneg_left _ hC
    exact Finset.single_le_sum (s := Finset.univ) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)

/-- One constant controls every nonempty word through a fixed finite order.
This is the low-frequency derivative input for the full density commutator. -/
theorem realLowCutoff_positive_words_le_order {n : ℕ} (χ : 𝓢(Point n, ℂ)) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : Lp ℂ ∞ (volume : Measure (Point n)))
      (g : Fin n → Lp ℂ ∞ (volume : Measure (Point n))),
      (∀ i, SobolevSpace.VectorValued.HasWeakDerivativeOn ⊤ [i] u (g i)) →
      ∀ (β : List (Fin n)), 0 < β.length → β.length ≤ m → ∀ x,
        ‖PDE.iteratedPartialDeriv β (realLowCutoff χ u) x‖ ≤ C * ∑ i : Fin n, ‖g i‖ := by
  classical
  choose C hC hb using (fun r : Fin m => realLowCutoff_positive_word_bound (n := n) χ r.val)
  refine ⟨∑ r : Fin m, C r, Finset.sum_nonneg (fun r _ => hC r), fun u g hg β hβ hm x => ?_⟩
  let r : Fin m := ⟨β.length - 1, by omega⟩
  have he := hb r u g hg β (by dsimp [r]; omega) x
  apply he.trans
  apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg (fun _ _ => norm_nonneg _))
  exact Finset.single_le_sum (s := Finset.univ) (fun r _ => hC r) (Finset.mem_univ r)

end
end EAS.HomogeneousEmbedding

#print axioms EAS.HomogeneousEmbedding.realLowCutoff_positive_word_bound
#print axioms EAS.HomogeneousEmbedding.realLowCutoff_positive_words_le_order
