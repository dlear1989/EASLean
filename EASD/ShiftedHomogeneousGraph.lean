import EASD.HomogeneousDerivativeProducts

open MeasureTheory SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal

namespace EAS.MixedSobolev
noncomputable section

/-- A bounded first weak derivative of a homogeneous order-(k+1) datum is an
actual homogeneous order-k graph, with the original top derivative coordinates.
This supplies the shifted interpolation needed for transport commutators. -/
theorem exists_shifted_homogeneous_graph {n k : ℕ} [NeZero n]
    (U : VelocitySpace n (k + 1) ℝ) (i : Fin n)
    (g : Lp ℝ ∞ (volume : Measure (Point n)))
    (hg : HasWeakDerivativeOn Set.univ [i] U.val.1 g) :
    ∃ V : VelocitySpace n k ℝ,
      V.val.1 = g ∧ ∀ a : Fin k → Fin n, V.val.2 a = U.val.2 (Fin.cons i a) := by
  obtain ⟨d, hd, _⟩ := homogeneous_intermediate_derivatives_local U
  let D (β : List (Fin n)) : Point n → ℝ :=
    if hb : β.length ≤ k then d (derivIndexOfList (i :: β) (by simp; omega)) else 0
  have hD (β : List (Fin n)) (hβ : β.length ≤ k) :
      HasWeakDerivativeOn Set.univ (i :: β) U.val.1 (D β) := by
    dsimp only [D]
    rw [dite_eq_left hβ]
    exact (hd _).perm (derivIndexOfList_toList_perm (i :: β) (by simp; omega))
  have hD0 : LocallyIntegrableOn (D []) Set.univ volume :=
    (hD [] (by simp)).locallyIntegrable_g
  have hstep (β : List (Fin n)) (j : Fin n) (hβ : β.length < k) :
      HasWeakDerivativeOn Set.univ [j] (D β) (D (β ++ [j])) := by
    apply (hD β hβ.le).cancel_prefix_append_single j
    simpa only [List.cons_append] using hD (β ++ [j]) (by simp; omega)
  have hb : (D [] : Point n → ℝ) =ᵐ[domainMeasure n Set.univ] g :=
    (hD [] (by simp)).unique_ae isOpen_univ hg
  have hgraph : (g, fun a : Fin k → Fin n => U.val.2 (Fin.cons i a)) ∈ graph n k ℝ := by
    apply (mem_graph_iff_weak _).mpr
    intro a
    have ht : (D (List.ofFn a) : Point n → ℝ) =ᵐ[domainMeasure n Set.univ]
        (U.val.2 (Fin.cons i a)) := by
      have hw : HasWeakDerivativeOn Set.univ (i :: List.ofFn a) U.val.1
          (U.val.2 (Fin.cons i a)) := by
        have hv := SobolevSpace.VectorValued.hasWeakDerivativeOn_real_iff.mp
          ((mem_graph_iff_weak U.val).mp U.property (Fin.cons i a))
        simpa only [List.ofFn_cons, TopologicalSpace.Opens.coe_top] using hv
      exact (hD (List.ofFn a) (by simp)).unique_ae isOpen_univ hw
    apply SobolevSpace.VectorValued.hasWeakDerivativeOn_real_iff.mpr
    exact (hasWeakDerivativeOn_of_append_single_chain_order k D hD0 hstep
      (List.ofFn a) (by simp)).congr_ae hb ht
  exact ⟨⟨(g, fun a => U.val.2 (Fin.cons i a)), hgraph⟩, rfl, fun _ => rfl⟩

end
end EAS.MixedSobolev

#print axioms EAS.MixedSobolev.exists_shifted_homogeneous_graph
