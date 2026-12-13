import EAS.AlignmentCbOne
import EAS.ClassicalComponentBounds

namespace EAS.AlignmentVectorCbOne

open MeasureTheory
open scoped NNReal Topology BigOperators BoundedContinuousFunction

/-- The actual vector alignment, assembled from its integral components. -/
noncomputable def alignment {d : ℕ} (σ : ℝ) (ρ : OriginSpace d → ℝ)
    (u : OriginSpace d → OriginSpace d) (x : OriginSpace d) : OriginSpace d :=
  ∑ j : Fin (d + 1), EAS.AlignmentIntegrability.alignment σ ρ (fun y => (u y) j) x •
    EuclideanSpace.single j 1

@[simp] theorem alignment_apply {d : ℕ} (σ : ℝ) (ρ : OriginSpace d → ℝ)
    (u : OriginSpace d → OriginSpace d) (x : OriginSpace d) (j : Fin (d + 1)) :
    alignment σ ρ u x j = EAS.AlignmentIntegrability.alignment σ ρ (fun y => (u y) j) x := by
  simp [alignment, Pi.single_apply, mul_ite]

/-- Finite-dimensional assembly preserves boundedness of the genuine
continuous derivative. No extra scalar-component assumption remains. -/
theorem exists_bounded_derivative {d : ℕ} {σ M U : ℝ} {K : ℝ≥0}
    (ρ : OriginSpace d → ℝ) (u : OriginSpace d → OriginSpace d)
    (Du : OriginSpace d → OriginSpace d →L[ℝ] OriginSpace d)
    (hσ : 0 ≤ σ) (hdim : σ < (d : ℝ) + 1) (hρ : Integrable ρ)
    (hM : ∀ y, |ρ y| ≤ M) (hu : LipschitzWith K u) (hU : ∀ y, ‖u y‖ ≤ U)
    (huD : ∀ x, HasFDerivAt u (Du x) x) (hDc : Continuous Du) :
    ∃ (A : OriginSpace d →ᵇ OriginSpace d)
      (DA : OriginSpace d →ᵇ (OriginSpace d →L[ℝ] OriginSpace d)),
      (∀ x, A x = alignment σ ρ u x) ∧ (∀ x, HasFDerivAt A (DA x) x) := by
  have hex (j : Fin (d + 1)) := EAS.AlignmentCbOne.exists_bounded_derivative
    ρ (fun y => (u y) j) (fun x => (EuclideanSpace.proj j).comp (Du x)) hσ hdim hρ hM
    (EAS.ClassicalComponentBounds.component_lipschitz u hu j)
    (fun y => (PiLp.norm_apply_le (u y) j).trans (hU y))
    (fun x => by
      simpa only [Function.comp_def, PiLp.proj_apply] using
        (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp x (huD x))
    ((ContinuousLinearMap.compL ℝ (OriginSpace d) (OriginSpace d) ℝ
      (EuclideanSpace.proj j)).continuous.comp hDc)
  choose a Da ha hDa hd hbound hDbound using hex
  let F : OriginSpace d → OriginSpace d := fun x =>
    ∑ j : Fin (d + 1), a j x • EuclideanSpace.single j 1
  let G : OriginSpace d → (OriginSpace d →L[ℝ] OriginSpace d) := fun x =>
    ∑ j : Fin (d + 1), (Da j x).smulRight (EuclideanSpace.single j 1)
  have hFD (x : OriginSpace d) : HasFDerivAt F (G x) x :=
    HasFDerivAt.fun_sum (fun j _ => (hd j x).smul_const _)
  have hFc : Continuous F := continuous_iff_continuousAt.mpr (fun x => (hFD x).continuousAt)
  have hGc : Continuous G := by
    apply continuous_finsetSum
    intro j _
    exact ((ContinuousLinearMap.smulRightL ℝ (OriginSpace d) (OriginSpace d)).flip
      (EuclideanSpace.single j 1)).continuous.comp (Da j).continuous
  let B : ℝ := (2 * U) * (M * EAS.SingularConvolution.unitKernelMass d σ + ∫ y, |ρ y|)
  let DB : ℝ := ((d + 1 : ℕ) : ℝ) * ((σ + 1) * (K : ℝ) *
    (M * EAS.SingularConvolution.unitKernelMass d σ + ∫ y, |ρ y|))
  have hFb (x : OriginSpace d) : ‖F x‖ ≤ ∑ _j : Fin (d + 1), B := by
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro j _
    simpa only [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs] using hbound j x
  have hGb (x : OriginSpace d) : ‖G x‖ ≤ ∑ _j : Fin (d + 1), DB := by
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro j _
    simpa only [ContinuousLinearMap.norm_smulRight_apply, PiLp.norm_single, norm_one, mul_one] using hDbound j x
  let A := BoundedContinuousFunction.ofNormedAddCommGroup F hFc _ hFb
  let DA := BoundedContinuousFunction.ofNormedAddCommGroup G hGc _ hGb
  refine ⟨A, DA, ?_, hFD⟩
  intro x
  change F x = alignment σ ρ u x
  simp only [F, alignment, ha]

end EAS.AlignmentVectorCbOne

#print axioms EAS.AlignmentVectorCbOne.exists_bounded_derivative
