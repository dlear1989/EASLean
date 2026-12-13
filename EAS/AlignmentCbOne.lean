import EAS.AlignmentFrechet

namespace EAS.AlignmentCbOne

open MeasureTheory
open scoped NNReal Topology BigOperators BoundedContinuousFunction

/-- A spatially uniform bound for the full singular derivative. -/
theorem gradient_norm_le {d : ℕ} {σ M : ℝ} {K : ℝ≥0}
    (ρ v : OriginSpace d → ℝ) (Dv : OriginSpace d → OriginSpace d →L[ℝ] ℝ)
    (hσ : 0 ≤ σ) (hdim : σ < (d : ℝ) + 1) (hρ : Integrable ρ)
    (hM : ∀ y, |ρ y| ≤ M) (hv : LipschitzWith K v)
    (hvD : ∀ x, HasFDerivAt v (Dv x) x) (x : OriginSpace d) :
    ‖EAS.AlignmentFrechet.gradient σ ρ v Dv x‖ ≤
      ((d + 1 : ℕ) : ℝ) * ((σ + 1) * (K : ℝ) *
        (M * EAS.SingularConvolution.unitKernelMass d σ + ∫ y, |ρ y|)) := by
  calc
    _ ≤ ∑ i : Fin (d + 1), |EAS.AlignmentFrechet.gradient σ ρ v Dv x
        (EuclideanSpace.single i 1)| := EAS.CoordinateDual.norm_le_sum _
    _ ≤ ∑ _i : Fin (d + 1), (σ + 1) * (K : ℝ) *
        (M * EAS.SingularConvolution.unitKernelMass d σ + ∫ y, |ρ y|) := by
      apply Finset.sum_le_sum
      intro i _
      rw [EAS.AlignmentFrechet.gradient_apply_single]
      exact EAS.AlignmentGradientBound.gradient_abs_le i hσ hdim hρ hM hv x _
        (EAS.AlignmentFrechet.coordinate_bound (fun z => (hvD z).le_of_lipschitz hv) x i)
    _ = _ := by simp

/-- The actual singular alignment is C_b^1: both it and its genuine
Frechet derivative are bounded continuous functions. This analytic form
allows signed L1/Linf density, without assuming its continuity. The
Sobolev-to-classical embedding of the article is a separate interface. -/
theorem exists_bounded_derivative {d : ℕ} {σ M U : ℝ} {K : ℝ≥0}
    (ρ v : OriginSpace d → ℝ) (Dv : OriginSpace d → OriginSpace d →L[ℝ] ℝ)
    (hσ : 0 ≤ σ) (hdim : σ < (d : ℝ) + 1) (hρ : Integrable ρ)
    (hM : ∀ y, |ρ y| ≤ M) (hv : LipschitzWith K v) (hU : ∀ y, |v y| ≤ U)
    (hvD : ∀ x, HasFDerivAt v (Dv x) x) (hDc : Continuous Dv) :
    ∃ (A : OriginSpace d →ᵇ ℝ) (DA : OriginSpace d →ᵇ (OriginSpace d →L[ℝ] ℝ)),
      (∀ x, A x = EAS.AlignmentIntegrability.alignment σ ρ v x) ∧
      (∀ x, DA x = EAS.AlignmentFrechet.gradient σ ρ v Dv x) ∧
      (∀ x, HasFDerivAt A (DA x) x) ∧
      (∀ x, |A x| ≤ (2 * U) *
        (M * EAS.SingularConvolution.unitKernelMass d σ + ∫ y, |ρ y|)) ∧
      (∀ x, ‖DA x‖ ≤ ((d + 1 : ℕ) : ℝ) * ((σ + 1) * (K : ℝ) *
        (M * EAS.SingularConvolution.unitKernelMass d σ + ∫ y, |ρ y|))) := by
  have hd := EAS.AlignmentFrechet.hasFDerivAt ρ v Dv hσ hdim hρ hM hv hU hvD
  have hc : Continuous (EAS.AlignmentIntegrability.alignment σ ρ v) :=
    continuous_iff_continuousAt.mpr (fun x => (hd x).continuousAt)
  have hgc := EAS.AlignmentFrechet.continuous_gradient ρ v Dv hσ hdim hρ hM hv hU hvD hDc
  let A : OriginSpace d →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup _ hc
    ((2 * U) * (M * EAS.SingularConvolution.unitKernelMass d σ + ∫ y, |ρ y|))
    (fun x => by simpa only [Real.norm_eq_abs] using (EAS.AlignmentContinuity.abs_bound
      hσ hdim hρ hM hv.continuous hU x))
  let DA : OriginSpace d →ᵇ (OriginSpace d →L[ℝ] ℝ) :=
    BoundedContinuousFunction.ofNormedAddCommGroup _ hgc
      (((d + 1 : ℕ) : ℝ) * ((σ + 1) * (K : ℝ) *
        (M * EAS.SingularConvolution.unitKernelMass d σ + ∫ y, |ρ y|)))
      (gradient_norm_le ρ v Dv hσ hdim hρ hM hv hvD)
  exact ⟨A, DA, (fun _ => rfl), (fun _ => rfl), hd,
    EAS.AlignmentContinuity.abs_bound hσ hdim hρ hM hv.continuous hU,
    gradient_norm_le ρ v Dv hσ hdim hρ hM hv hvD⟩

/-- The singular alignment is continuously Frechet differentiable. -/
theorem contDiff {d : ℕ} {σ M U : ℝ} {K : ℝ≥0}
    (ρ v : OriginSpace d → ℝ) (Dv : OriginSpace d → OriginSpace d →L[ℝ] ℝ)
    (hσ : 0 ≤ σ) (hdim : σ < (d : ℝ) + 1) (hρ : Integrable ρ)
    (hM : ∀ y, |ρ y| ≤ M) (hv : LipschitzWith K v) (hU : ∀ y, |v y| ≤ U)
    (hvD : ∀ x, HasFDerivAt v (Dv x) x) (hDc : Continuous Dv) :
    ContDiff ℝ 1 (EAS.AlignmentIntegrability.alignment σ ρ v) :=
  contDiff_one_iff_hasFDerivAt.mpr ⟨EAS.AlignmentFrechet.gradient σ ρ v Dv,
    EAS.AlignmentFrechet.continuous_gradient ρ v Dv hσ hdim hρ hM hv hU hvD hDc,
    EAS.AlignmentFrechet.hasFDerivAt ρ v Dv hσ hdim hρ hM hv hU hvD⟩

end EAS.AlignmentCbOne

#print axioms EAS.AlignmentCbOne.gradient_norm_le
#print axioms EAS.AlignmentCbOne.exists_bounded_derivative

#print axioms EAS.AlignmentCbOne.contDiff
