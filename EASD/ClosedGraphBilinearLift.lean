import EASD.ClosedGraphInclusion

namespace EAS.MixedSobolev
noncomputable section

/-- A bilinear map into a common normed space lifts continuously to a Banach
space embedded there, provided every actual product belongs to that space.
Two closed-graph arguments give a uniform bilinear bound. -/
def closedGraphBilinearLift {X Y Z T : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup T] [NormedSpace ℝ T] [CompleteSpace T]
    (A : X →L[ℝ] Y →L[ℝ] Z) (B : T →L[ℝ] Z) (hB : Function.Injective B)
    (hmem : ∀ x : X, ∀ y : Y, ∃ t : T, B t = A x y) : X →L[ℝ] Y →L[ℝ] T := by
  let : NormedAddCommGroup (Y →L[ℝ] T) := inferInstance
  let : NormedSpace ℝ (Y →L[ℝ] T) := inferInstance
  let : NormedAddCommGroup (Y →L[ℝ] Z) := inferInstance
  let : NormedSpace ℝ (Y →L[ℝ] Z) := inferInstance
  let C : (Y →L[ℝ] T) →L[ℝ] Y →L[ℝ] Z := ContinuousLinearMap.compL ℝ Y T Z B
  have hC : Function.Injective C := by
    intro f g hfg
    ext y
    apply hB
    exact congrArg (fun L : Y →L[ℝ] Z => L y) hfg
  apply closedGraphInclusion A C hC
  intro x
  refine ⟨closedGraphInclusion (A x) B hB (hmem x), ?_⟩
  ext y
  exact closedGraphInclusion_base (A x) B hB (hmem x) y

@[simp] theorem closedGraphBilinearLift_base {X Y Z T : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup T] [NormedSpace ℝ T] [CompleteSpace T]
    (A : X →L[ℝ] Y →L[ℝ] Z) (B : T →L[ℝ] Z) (hB : Function.Injective B)
    (hmem : ∀ x : X, ∀ y : Y, ∃ t : T, B t = A x y) (x : X) (y : Y) :
    B (closedGraphBilinearLift A B hB hmem x y) = A x y := by
  let C : (Y →L[ℝ] T) →L[ℝ] Y →L[ℝ] Z := ContinuousLinearMap.compL ℝ Y T Z B
  have hC : Function.Injective C := by
    intro f g hfg
    ext z
    apply hB
    exact congrArg (fun L : Y →L[ℝ] Z => L z) hfg
  have h : C (closedGraphBilinearLift A B hB hmem x) = A x := by
    apply closedGraphInclusion_base
    exact hC
  exact congrArg (fun L : Y →L[ℝ] Z => L y) h

end
end EAS.MixedSobolev

#print axioms EAS.MixedSobolev.closedGraphBilinearLift
#print axioms EAS.MixedSobolev.closedGraphBilinearLift_base
