import EASD.FrequencyGraphSplit

open MeasureTheory SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal Sobolev

namespace EAS.MixedSobolev
noncomputable section

/-- The true bounded homogeneous datum has all intermediate weak derivatives
locally in L². These derivatives are constructed from the verified low/high
split. This does not assert their global Gagliardo--Nirenberg integrability. -/
theorem homogeneous_intermediate_derivatives_local {n k : ℕ} [NeZero n]
    (U : VelocitySpace n k ℝ) :
    ∃ d : DerivIndex n k → Point n → ℝ,
      (∀ a, HasWeakDerivativeOn Set.univ a.toList U.val.1 (d a)) ∧
      ∀ a, ∀ O : Set (Point n), Bornology.IsBounded O →
        MemLp (d a) 2 (domainMeasure n O) := by
  have hv (j : Fin n) : SobolevSpace.VectorValued.HasWeakDerivativeOn ⊤
      (List.replicate k j) U.val.1 (U.val.2 (fun _ => j)) := by
    have h := (mem_graph_iff_weak U.val).mp U.property (fun _ => j)
    simpa only [List.ofFn_const] using h
  obtain ⟨L, H, hsplit⟩ := EAS.HomogeneousEmbedding.real_frequency_graph_split
    (m := k) U.val.1 (fun j => U.val.2 (fun _ => j)) hv
  let d : DerivIndex n k → Point n → ℝ := fun a x => L.val a x + H.val a x
  refine ⟨d, ?_, ?_⟩
  · intro a
    have hweak := hasWeakDerivativeOn_add (L.property a) (H.property a)
    have hb : (fun x => baseRepresentative L x + baseRepresentative H x) =ᵐ[domainMeasure n Set.univ]
        (U.val.1 : Point n → ℝ) := by
      simpa only [domainMeasure, Measure.restrict_univ] using hsplit.symm
    exact hweak.congr_ae hb Filter.EventuallyEq.rfl
  · intro a O hO
    let : IsFiniteMeasure (domainMeasure n O) :=
      isFiniteMeasure_domainMeasure_of_isBounded hO
    have hμ : domainMeasure n O ≤ domainMeasure n Set.univ :=
      Measure.restrict_mono (Set.subset_univ O) le_rfl
    have hl : MemLp (L.val a) 2 (domainMeasure n O) :=
      ((Lp.memLp (L.val a)).mono_measure hμ).mono_exponent le_top
    have hh : MemLp (H.val a) 2 (domainMeasure n O) :=
      (Lp.memLp (H.val a)).mono_measure hμ
    exact hl.add hh

end
end EAS.MixedSobolev

#print axioms EAS.MixedSobolev.homogeneous_intermediate_derivatives_local
