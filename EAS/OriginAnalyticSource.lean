import EAS.OriginAlignmentDerivative

namespace EAS.OriginAnalyticSource

open MeasureTheory
open scoped NNReal

noncomputable def axisFields {d : ℕ} (u : OriginSpace d → OriginSpace d)
    (k : Fin (d + 1)) (s : ℝ) : ℝ :=
  (u (s • EuclideanSpace.single (0 : Fin (d + 1)) 1)) k

/-- The spatial source identity at the origin now uses the proved
singular alignment derivative, rather than assuming that derivative.
The remaining spatial inputs are derivatives of the velocity/gradient
and the coordinate parity supplied by the classical solution class. -/
theorem source_derivative {d : ℕ} {σ M U : ℝ} {K : ℝ≥0}
    {ρ : OriginSpace d → ℝ} {u : OriginSpace d → OriginSpace d}
    (hσ : 0 ≤ σ) (hdim : σ < (d : ℝ) + 1)
    (hρ : Integrable ρ) (hM : ∀ y, |ρ y| ≤ M)
    (hu : LipschitzWith K u) (hu0 : u 0 = 0) (hUb : ∀ y, ‖u y‖ ≤ U)
    (V : Fin (d + 1) → ℝ → ℝ) (dU dV : Fin (d + 1) → ℝ)
    (hU : ∀ k, HasDerivAt (axisFields u k) (dU k) 0)
    (hV : ∀ k, HasDerivAt (V k) (dV k) 0)
    (heven : ∀ j : Fin d, ∀ s, axisFields u j.succ (-s) = axisFields u j.succ s)
    (hlong : V 0 0 = dU 0) (dLong : ℝ → ℝ)
    (hLong : ∀ s, HasDerivAt (axisFields u 0) (dLong s) s) :
    HasDerivAt (fun s : ℝ =>
      EAS.AlignmentIntegrability.alignment σ ρ (fun y => (u y) 0)
        (s • EuclideanSpace.single (0 : Fin (d + 1)) 1) -
      ∑ k, axisFields u k s * V k s)
      (-(dU 0)^2 - EAS.originConvolution σ ρ * dU 0 +
        σ * EAS.OriginAssembly.coordinateFlux σ ρ u 0) 0 := by
  have hunique : dLong 0 = dU 0 := (hLong 0).unique (hU 0)
  have hA := EAS.OriginAlignmentDerivative.longitudinal_at_origin
    hσ hdim hρ hM hu hu0 hUb dLong hLong
  rw [hunique] at hA
  have hA' : HasDerivAt (fun s : ℝ =>
      EAS.AlignmentIntegrability.alignment σ ρ (fun y => (u y) 0)
        (s • EuclideanSpace.single (0 : Fin (d + 1)) 1))
      (σ * EAS.OriginAssembly.coordinateFlux σ ρ u 0 -
        EAS.originConvolution σ ρ * dU 0) 0 := by
    convert hA using 1
    ring
  exact EAS.OriginVelocity.source_derivative_from_alignment_and_parity
    (axisFields u) V dU dV _ σ (EAS.originConvolution σ ρ)
    (EAS.OriginAssembly.coordinateFlux σ ρ u 0) hU hV
    (fun k => by simp only [axisFields, zero_smul, hu0, PiLp.zero_apply])
    heven hlong hA'

end EAS.OriginAnalyticSource

#print axioms EAS.OriginAnalyticSource.source_derivative
