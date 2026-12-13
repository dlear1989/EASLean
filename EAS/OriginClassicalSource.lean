import EAS.OriginLongitudinalFields
import EAS.AlignmentTime
import EAS.OriginSourceLipschitz

namespace EAS.OriginClassicalSource

open MeasureTheory
open scoped NNReal BigOperators BoundedContinuousFunction

noncomputable def spatialSource {d : ℕ} (σ : ℝ) (ρ : OriginSpace d →ᵇ ℝ)
    (u : OriginSpace d →ᵇ OriginSpace d)
    (Du : OriginSpace d →ᵇ (OriginSpace d →L[ℝ] OriginSpace d)) (x : ℝ) : ℝ :=
  EAS.AlignmentIntegrability.alignment σ ρ (EAS.AlignmentTime.component 0 u)
    (EAS.OriginLongitudinalFields.axis x) -
      (Du (EAS.OriginLongitudinalFields.axis x) (u (EAS.OriginLongitudinalFields.axis x))) 0

/-- The genuine convection term agrees with the coordinate expression
used by the origin transport and cancellation lemmas. -/
theorem convection_eq_sum {d : ℕ} (u : OriginSpace d → OriginSpace d)
    (Du : OriginSpace d → OriginSpace d →L[ℝ] OriginSpace d) (y : OriginSpace d) :
    (Du y (u y)) 0 = ∑ k : Fin (d + 1),
      (u y) k * (Du y (EuclideanSpace.single k 1)) 0 := by
  have h := EAS.ClassicalContinuitySpatial.linear_apply_eq_sum
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (d + 1))).comp (Du y)) (u y)
  simp only [ContinuousLinearMap.comp_apply, PiLp.proj_apply] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- The origin source derivative with every first and second spatial
derivative supplied by the actual classical velocity fields. -/
theorem derivative_at_origin {d : ℕ} {σ M U : ℝ} {K : ℝ≥0}
    (ρ : OriginSpace d →ᵇ ℝ) (u : OriginSpace d →ᵇ OriginSpace d)
    (Du : OriginSpace d →ᵇ (OriginSpace d →L[ℝ] OriginSpace d))
    (DDu : OriginSpace d → OriginSpace d →L[ℝ] (OriginSpace d →L[ℝ] OriginSpace d))
    (hσ : 0 ≤ σ) (hdim : σ < (d : ℝ) + 1)
    (hρ : Integrable ρ) (hM : ∀ y, |ρ y| ≤ M)
    (hu : LipschitzWith K u) (hu0 : u 0 = 0) (hUb : ∀ y, ‖u y‖ ≤ U)
    (hDu : ∀ y, HasFDerivAt u (Du y) y)
    (hDDu : ∀ y, HasFDerivAt Du (DDu y) y)
    (heven : ∀ j : Fin d, ∀ s, (u (EAS.OriginLongitudinalFields.axis (-s))) j.succ =
      (u (EAS.OriginLongitudinalFields.axis s)) j.succ) :
    HasDerivAt (spatialSource σ ρ u Du)
      (-((Du 0 (EuclideanSpace.single (0 : Fin (d + 1)) 1)) 0)^2 -
        EAS.originConvolution σ ρ * ((Du 0 (EuclideanSpace.single (0 : Fin (d + 1)) 1)) 0) +
        σ * EAS.OriginAssembly.coordinateFlux σ ρ u 0) 0 := by
  let e : Fin (d + 1) → OriginSpace d := fun k => EuclideanSpace.single k 1
  let V : Fin (d + 1) → ℝ → ℝ := fun k s => (Du (EAS.OriginLongitudinalFields.axis s) (e k)) 0
  let dU : Fin (d + 1) → ℝ := fun k => (Du 0 (e 0)) k
  let dV : Fin (d + 1) → ℝ := fun k => (DDu 0 (e 0) (e k)) 0
  let dLong : ℝ → ℝ := fun s => (Du (EAS.OriginLongitudinalFields.axis s) (e 0)) 0
  have hU (k : Fin (d + 1)) : HasDerivAt (EAS.OriginAnalyticSource.axisFields u k) (dU k) 0 := by
    convert EAS.OriginLongitudinalFields.axis_component_derivative u Du hDu k 0 using 1 <;>
      simp only [EAS.OriginLongitudinalFields.axis, zero_smul, dU, e]
    ext r
    rfl
  have hV (k : Fin (d + 1)) : HasDerivAt (V k) (dV k) 0 := by
    simpa only [V, dV, e, EAS.OriginLongitudinalFields.axis, zero_smul] using
      EAS.OriginLongitudinalFields.axis_gradient_derivative Du DDu hDDu k 0
  have hLong (s : ℝ) : HasDerivAt (EAS.OriginAnalyticSource.axisFields u 0) (dLong s) s :=
    EAS.OriginLongitudinalFields.axis_component_derivative u Du hDu 0 s
  have h := EAS.OriginAnalyticSource.source_derivative hσ hdim hρ hM hu hu0 hUb
    V dU dV hU hV heven (by simp [V, dU, EAS.OriginLongitudinalFields.axis]) dLong hLong
  convert h using 1
  · ext s
    dsimp only [spatialSource, EAS.OriginAnalyticSource.axisFields, V, e,
      EAS.OriginLongitudinalFields.axis, EAS.AlignmentTime.component_apply]
    rw [convection_eq_sum]
    have hcomp : (⇑(EAS.AlignmentTime.component (0 : Fin (d + 1)) u)) =
        (fun y => (u y) 0) := by
      funext y
      exact EAS.AlignmentTime.component_apply 0 u y
    rw [hcomp]

end EAS.OriginClassicalSource

#print axioms EAS.OriginClassicalSource.derivative_at_origin
