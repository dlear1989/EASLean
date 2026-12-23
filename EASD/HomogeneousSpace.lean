import EASD.MixedPairing

open MeasureTheory SobolevSpace.VectorValued TopologicalSpace Set
open scoped ENNReal Distributions

namespace EAS.MixedSobolev
noncomputable section

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- The velocity is in L∞; only its order-k derivatives are in L². -/
abbrev Ambient (n k : ℕ) (F : Type*) [NormedAddCommGroup F] :=
  Lp F ⊤ (volume : Measure (Point n)) ×
    ((Fin k → Fin n) → Lp F 2 (volume : Measure (Point n)))

/-- Integration-by-parts defect against one real test function. -/
def constraint {n k : ℕ} (a : Fin k → Fin n) (φ : Test n) :
    Ambient n k F →L[ℝ] F :=
  (testPairing ⊤ (iteratedPartialDerivTest (List.ofFn a) φ)).comp
      (ContinuousLinearMap.fst ℝ _ _) -
    ((-1 : ℝ) ^ k) • (testPairing 2 φ).comp
      ((ContinuousLinearMap.proj a).comp (ContinuousLinearMap.snd ℝ _ _))

/-- The bounded homogeneous Sobolev graph, retaining all weak top derivatives. -/
def graph (n k : ℕ) (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] :
    Submodule ℝ (Ambient n k F) :=
  ⨅ a : Fin k → Fin n, ⨅ φ : Test n, (constraint (F := F) a φ).ker

/-- Membership means that every test defect vanishes. -/
theorem mem_graph {n k : ℕ} (U : Ambient n k F) :
    U ∈ graph n k F ↔ ∀ a : Fin k → Fin n, ∀ φ : Test n, constraint a φ U = 0 := by
  simp [graph]

/-- The homogeneous graph is closed even though the base and derivatives have different exponents. -/
theorem graph_closed (n k : ℕ) : IsClosed (graph n k F : Set (Ambient n k F)) := by
  have heq : (graph n k F : Set (Ambient n k F)) =
      ⋂ a : Fin k → Fin n, ⋂ φ : Test n, {U | constraint (F := F) a φ U = 0} := by
    ext U
    simp [mem_graph]
  rw [heq]
  exact isClosed_iInter fun a => isClosed_iInter fun φ =>
    isClosed_eq (constraint (F := F) a φ).continuous continuous_const

/-- A Banach space realizing L∞ ∩ dotH^k without adding the L² norm of u. -/
abbrev VelocitySpace (n k : ℕ) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] := graph n k F

instance velocitySpace_complete (n k : ℕ) : CompleteSpace (VelocitySpace n k F) :=
  (graph_closed (F := F) n k).completeSpace_coe

/-- The abstract constraint is exactly the weak-derivative test identity. -/
theorem constraint_apply {n k : ℕ} (a : Fin k → Fin n) (φ : Test n) (U : Ambient n k F) :
    constraint a φ U =
      (∫ x, PDE.iteratedPartialDeriv (List.ofFn a) φ.toFun x • U.1 x) -
        (-1 : ℝ) ^ k • ∫ x, φ x • U.2 a x := by
  simp [constraint, testPairing_apply]

/-- No differential relation is hidden in the graph: these are precisely the
actual Banach-valued weak derivatives of its L∞ representative. -/
theorem mem_graph_iff_weak {n k : ℕ} (U : Ambient n k F) :
    U ∈ graph n k F ↔ ∀ a : Fin k → Fin n,
      HasWeakDerivativeOn ⊤ (List.ofFn a) U.1 (U.2 a) := by
  rw [mem_graph]
  constructor
  · intro h a
    refine ⟨((Lp.memLp U.1).locallyIntegrable le_top).locallyIntegrableOn _,
      ((Lp.memLp (U.2 a)).locallyIntegrable (by norm_num)).locallyIntegrableOn _, ?_⟩
    intro φ
    have hid := sub_eq_zero.mp ((constraint_apply a φ U).symm.trans (h a φ))
    simpa [SobolevSpace.domainMeasure] using hid
  · intro h a φ
    rw [constraint_apply, sub_eq_zero]
    simpa [SobolevSpace.domainMeasure] using (h a).integral_identity φ

/-- Concrete bounded homogeneous data define an element of the complete space,
with the original base function and all derivative representatives retained a.e. -/
theorem exists_velocitySpace {n k : ℕ} (u : Point n → F)
    (hu : MemLp u ⊤ volume) (g : (Fin k → Fin n) → Point n → F)
    (hg : ∀ a, MemLp (g a) 2 volume)
    (hw : ∀ a, HasWeakDerivativeOn ⊤ (List.ofFn a) u (g a)) :
    ∃ U : VelocitySpace n k F,
      (U.val.1 : Point n → F) =ᵐ[volume] u ∧
      ∀ a, (U.val.2 a : Point n → F) =ᵐ[volume] g a := by
  let A : Ambient n k F := (hu.toLp u, fun a => (hg a).toLp (g a))
  have hA : A ∈ graph n k F := by
    apply (mem_graph_iff_weak A).mpr
    intro a
    apply (hw a).congr_ae
    · simpa only [SobolevSpace.domainMeasure, Opens.coe_top, Measure.restrict_univ]
        using hu.coeFn_toLp.symm
    · simpa only [SobolevSpace.domainMeasure, Opens.coe_top, Measure.restrict_univ]
        using (hg a).coeFn_toLp.symm
  exact ⟨⟨A, hA⟩, hu.coeFn_toLp, fun a => (hg a).coeFn_toLp⟩

end
end EAS.MixedSobolev

#print axioms EAS.MixedSobolev.graph_closed
#print axioms EAS.MixedSobolev.mem_graph_iff_weak
#synth CompleteSpace (EAS.MixedSobolev.VelocitySpace 3 4 (EuclideanSpace ℝ (Fin 3)))

#print axioms EAS.MixedSobolev.exists_velocitySpace
