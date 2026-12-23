import EASD.HomogeneousSpace
import Mathlib.Analysis.Normed.Operator.Banach

open Filter
open scoped Topology

namespace EAS.MixedSobolev
noncomputable section

/-- A set-theoretic lift between Banach spaces is a bounded linear inclusion
when both spaces continuously embed into a common Hausdorff normed space.
This is the closed-graph strategy used for Sobolev inclusions in PDEAtlas. -/
def closedGraphInclusion {X Y Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (A : X →L[ℝ] Z) (B : Y →L[ℝ] Z) (hB : Function.Injective B)
    (hmem : ∀ x : X, ∃ y : Y, B y = A x) : X →L[ℝ] Y := by
  let f : X →ₗ[ℝ] Y := {
    toFun := fun x => (hmem x).choose
    map_add' := by
      intro x y
      apply hB
      calc
        _ = A (x + y) := (hmem (x + y)).choose_spec
        _ = A x + A y := A.map_add x y
        _ = B ((hmem x).choose + (hmem y).choose) := by
          rw [B.map_add, (hmem x).choose_spec, (hmem y).choose_spec]
    map_smul' := by
      intro c x
      apply hB
      calc
        _ = A (c • x) := (hmem (c • x)).choose_spec
        _ = c • A x := A.map_smul c x
        _ = B (c • (hmem x).choose) := by
          rw [B.map_smul, (hmem x).choose_spec] }
  exact ContinuousLinearMap.ofSeqClosedGraph (g := f) (by
    intro u x y hux huy
    apply hB
    have hAx := (A.continuous.tendsto x).comp hux
    have hBy := (B.continuous.tendsto y).comp huy
    have hf (i : ℕ) : B (f (u i)) = A (u i) := (hmem (u i)).choose_spec
    have hAy : Tendsto (fun i => A (u i)) atTop (𝓝 (B y)) := by
      simpa only [Function.comp_def, hf] using hBy
    exact (tendsto_nhds_unique hAy hAx).trans (hmem x).choose_spec.symm)

@[simp] theorem closedGraphInclusion_base {X Y Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (A : X →L[ℝ] Z) (B : Y →L[ℝ] Z) (hB : Function.Injective B)
    (hmem : ∀ x : X, ∃ y : Y, B y = A x) (x : X) :
    B (closedGraphInclusion A B hB hmem x) = A x := (hmem x).choose_spec

end
end EAS.MixedSobolev

#print axioms EAS.MixedSobolev.closedGraphInclusion
