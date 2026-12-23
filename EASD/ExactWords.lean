import EASD.CommonTime
open PDE
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace EAS.MixedSobolev EAS.DataApproximation
open EAS.HomogeneousEmbedding EAS.HomogeneousInterpolation
local notation "Pt" => EAS.MixedSobolev.Point
open scoped Gradient Laplacian ENNReal Sobolev Topology
namespace EAS.UniformTime
noncomputable section
variable {n k : ℕ}

def wordIndex (a : Fin k → Fin n) : Sym (Fin n) k :=
  ⟨(List.ofFn a : Multiset (Fin n)), by simp⟩

theorem wordIndex_surjective : Function.Surjective (wordIndex (n := n) (k := k)) := by
  intro b
  let l := b.toMultiset.toList
  have hl : l.length = k := by simp [l]
  let a := fun i : Fin k => l.get ⟨i.val,by rw [hl]; exact i.isLt⟩
  have ha : List.ofFn a = l := by
    apply List.ext_getElem
    · simp [hl]
    · intro i hi hj
      simp [a]
  refine ⟨a,?_⟩
  apply Subtype.ext
  change (List.ofFn a : Multiset (Fin n)) = b.toMultiset
  rw [ha]
  exact Multiset.coe_toList _

def word (b : Sym (Fin n) k) : Fin k → Fin n := (wordIndex_surjective b).choose

theorem index_word (b : Sym (Fin n) k) : wordIndex (word b) = b :=
  (wordIndex_surjective b).choose_spec

theorem word_injective : Function.Injective (word (n := n) (k := k)) :=
  Function.LeftInverse.injective index_word

/-- Each symmetric multi-index of exact order k contributes once. -/
def top (U : VelocitySpace n k (Pt n)) :=
  Real.sqrt (∑ b : Sym (Fin n) k, ‖U.val.2 (word b)‖^2)

theorem top_sq (U : VelocitySpace n k (Pt n)) :
    top U ^ 2 = ∑ b : Sym (Fin n) k, ‖U.val.2 (word b)‖^2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem word_eq (U : VelocitySpace n k (Pt n)) (a : Fin k → Fin n) :
    U.val.2 a = U.val.2 (word (wordIndex a)) := by
  have h := (mem_graph_iff_weak U.val).mp U.property
  have he : (List.ofFn (word (wordIndex a))).Perm (List.ofFn a) := by
    rw [← Multiset.coe_eq_coe]
    exact congrArg Sym.toMultiset (index_word (wordIndex a))
  apply Lp.ext
  simpa only [TopologicalSpace.Opens.coe_top,Measure.restrict_univ,domainMeasure] using
    (h a).ae_eq ((h _).perm he)

theorem top_comparison (U : VelocitySpace n k (Pt n)) :
    top U ≤ topWordEnergy U ∧
    topWordEnergy U ≤ Real.sqrt (Fintype.card (Fin k → Fin n)) * top U := by
  constructor
  · apply Real.sqrt_le_sqrt
    exact Finset.sum_le_sum_of_injOn word word_injective.injOn (Finset.subset_univ _)
      (fun _ _ => le_rfl) (fun _ _ _ => sq_nonneg _)
  · have hb (a : Fin k → Fin n) : ‖U.val.2 a‖^2 ≤ top U ^ 2 := by
      rw [word_eq U a,top_sq]
      exact Finset.single_le_sum (s := Finset.univ) (fun b _ => sq_nonneg ‖U.val.2 (word b)‖)
        (Finset.mem_univ (wordIndex a))
    have ht : 0 ≤ top U := Real.sqrt_nonneg _
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
      Finset.sum_le_sum (s := Finset.univ) (fun a _ => hb a)

end
end EAS.UniformTime
#print axioms EAS.UniformTime.wordIndex_surjective
#print axioms EAS.UniformTime.index_word
#print axioms EAS.UniformTime.word_injective
#print axioms EAS.UniformTime.top_sq
#print axioms EAS.UniformTime.word_eq
#print axioms EAS.UniformTime.top_comparison