import EAS.OriginClassicalSource
import EAS.ClassicalSpatialBounds

namespace EAS.OriginSourceUniformLip

open MeasureTheory
open scoped NNReal BigOperators BoundedContinuousFunction

/-- The uniform spatial Lipschitz bound for the actual PDE source on
the longitudinal axis, deduced from bounded classical derivatives.
Only the density L1/L∞ and velocity C_b^2 bounds enter the constant. -/
theorem source_lipschitz {d : ℕ} {σ M N : ℝ} {K KD U : ℝ≥0}
    (ρ : OriginSpace d →ᵇ ℝ) (u : OriginSpace d →ᵇ OriginSpace d)
    (Du : OriginSpace d →ᵇ (OriginSpace d →L[ℝ] OriginSpace d))
    (DDu : OriginSpace d → OriginSpace d →L[ℝ] (OriginSpace d →L[ℝ] OriginSpace d))
    (hσ : 0 ≤ σ) (hdim : σ < (d : ℝ) + 1)
    (hρ : Integrable ρ) (hM : ∀ y, |ρ y| ≤ M) (hN : (∫ y, |ρ y|) ≤ N)
    (hDu : ∀ y, HasFDerivAt u (Du y) y)
    (hDDu : ∀ y, HasFDerivAt Du (DDu y) y)
    (hU : ∀ y, ‖u y‖ ≤ (U : ℝ)) (hK : ∀ y, ‖Du y‖ ≤ (K : ℝ))
    (hKD : ∀ y, ‖DDu y‖ ≤ (KD : ℝ)) :
    LipschitzWith
      (Real.toNNReal ((σ + 1) * (K : ℝ) * (M * EAS.SingularConvolution.unitKernelMass d σ + N)) +
        ∑ _k : Fin (d + 1), (U * KD + K * K))
      (EAS.OriginClassicalSource.spatialSource σ ρ u Du) := by
  have huLip := EAS.ClassicalSpatialBounds.lipschitz_of_derivative_bound u Du hDu hK
  have hDuLip := EAS.ClassicalSpatialBounds.lipschitz_of_derivative_bound Du DDu hDDu hKD
  let X := EAS.OriginLongitudinalFields.axis (d := d)
  let W : Fin (d + 1) → ℝ → ℝ := fun k s => (u (X s)) k
  let V : Fin (d + 1) → ℝ → ℝ := fun k s => (Du (X s) (EuclideanSpace.single k 1)) 0
  let dv : ℝ → ℝ := fun s => (Du (X s) (EuclideanSpace.single (0 : Fin (d + 1)) 1)) 0
  have hcompLip := EAS.OriginAlignmentDerivative.component_lipschitz (0 : Fin (d + 1)) huLip
  have hcompU (y : OriginSpace d) : |(u y) 0| ≤ (U : ℝ) := by
    have hc : |(u y) 0| ≤ ‖u y‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (u y) 0
    exact hc.trans (hU y)
  have hd (s : ℝ) : HasDerivAt
      (fun r => (u (EAS.RegularizedAlignment.axis (0 : Fin (d + 1)) 0 r)) 0) (dv s) s := by
    convert EAS.OriginLongitudinalFields.axis_component_derivative u Du hDu (0 : Fin (d + 1)) s using 1
    ext r
    simp only [EAS.RegularizedAlignment.axis, EAS.OriginLongitudinalFields.axis, zero_add]
  have hA := EAS.AlignmentGradientBound.alignment_axis_lipschitz (0 : Fin (d + 1))
    hσ hdim hρ hM hcompLip hcompU 0 dv hd
  have hAle : Real.toNNReal ((σ + 1) * (K : ℝ) *
      (M * EAS.SingularConvolution.unitKernelMass d σ + ∫ y, |ρ y|)) ≤
      Real.toNNReal ((σ + 1) * (K : ℝ) * (M * EAS.SingularConvolution.unitKernelMass d σ + N)) := by
    apply Real.toNNReal_le_toNNReal
    gcongr
  have hAU := hA.weaken hAle
  have hW (k : Fin (d + 1)) : LipschitzWith K (W k) := by
    simpa only [mul_one, Function.comp_def] using
      (EAS.OriginAlignmentDerivative.component_lipschitz k huLip).comp
        (EAS.ClassicalSpatialBounds.axis_lipschitz d)
  have hV (k : Fin (d + 1)) : LipschitzWith KD (V k) := by
    simpa only [mul_one, Function.comp_def] using
      (EAS.ClassicalSpatialBounds.derivative_component_lipschitz Du hDuLip k 0).comp
        (EAS.ClassicalSpatialBounds.axis_lipschitz d)
  have hWb (k : Fin (d + 1)) (s : ℝ) : |W k s| ≤ (U : ℝ) := by
    have hc : |(u (X s)) k| ≤ ‖u (X s)‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (u (X s)) k
    exact hc.trans (hU (X s))
  have hVb (k : Fin (d + 1)) (s : ℝ) : |V k s| ≤ (K : ℝ) :=
    (EAS.ClassicalSpatialBounds.derivative_component_bound (Du (X s)) k 0).trans (hK (X s))
  have hC := EAS.OriginSourceLipschitz.convection_lipschitz W V
    (fun _ => K) (fun _ => KD) (fun _ => U) (fun _ => K) hW hV hWb hVb
  convert hAU.sub hC using 1
  ext s
  dsimp only [EAS.OriginClassicalSource.spatialSource, W, V, X]
  rw [EAS.OriginClassicalSource.convection_eq_sum]
  have hcomp : (⇑(EAS.AlignmentTime.component (0 : Fin (d + 1)) u)) =
      (fun y => (u y) 0) := by
    funext y
    exact EAS.AlignmentTime.component_apply 0 u y
  rw [hcomp]
  simp only [EAS.RegularizedAlignment.axis, EAS.OriginLongitudinalFields.axis, zero_add]

end EAS.OriginSourceUniformLip

#print axioms EAS.OriginSourceUniformLip.source_lipschitz
