import EAS.L1Bilinear
import EAS.ClassicalDensityW11
import EAS.ClassicalDensityDifferenceIntegral
import EAS.ClassicalTrace

namespace EAS.ClassicalDensitySourceL1

open MeasureTheory Set Filter
open scoped NNReal Topology BoundedContinuousFunction

noncomputable def traceL (d : ℕ) : (OriginSpace d →L[ℝ] OriginSpace d) →L[ℝ] ℝ :=
  ∑ j : Fin (d + 1), (EuclideanSpace.proj j).comp
    (ContinuousLinearMap.apply ℝ (OriginSpace d) (EuclideanSpace.single j 1))

@[simp] theorem traceL_apply {d : ℕ} (D : OriginSpace d →L[ℝ] OriginSpace d) :
    traceL d D = EAS.ClassicalTrace.trace D := by
  simp [traceL, EAS.ClassicalTrace.trace]

/-- The density family is genuinely continuous in L1 after canonical
extension; this is already part of the classical solution interface. -/
theorem density {d : ℕ} {T σ : ℝ} {hT : 0 ≤ T}
    (sol : EAS.ClassicalInterval.Solution d T hT σ) :
    EAS.L1Continuous (fun s => EAS.ClassicalDensityCharacteristics.density sol s) := by
  have h : EAS.L1Continuous (fun t => sol.fields.density t) := by
    refine ⟨sol.fields.density_integrable, ?_⟩
    intro t
    simpa only [Real.norm_eq_abs] using sol.fields.density_L1_continuous t
  exact h.comp (projIcc 0 T hT) continuous_projIcc

/-- The W11 assumption supplies genuine L1 continuity of the derivative,
not just its bounded continuous spatial norm. -/
theorem densityDerivative {d : ℕ} {T σ : ℝ} {hT : 0 ≤ T}
    (sol : EAS.ClassicalInterval.Solution d T hT σ)
    (hr : EAS.ClassicalDensityW11.Regular sol.fields) :
    EAS.L1Continuous (fun s => EAS.ClassicalInterval.extend
      (F := OriginSpace d →ᵇ (OriginSpace d →L[ℝ] ℝ)) hT sol.fields.densityDeriv s) := by
  have h : EAS.L1Continuous (fun t => sol.fields.densityDeriv t) := by
    refine ⟨fun t => (integrable_norm_iff (sol.fields.densityDeriv t).continuous.aestronglyMeasurable).mp
      (hr.integrable t), hr.continuous_L1⟩
  exact h.comp (projIcc 0 T hT) continuous_projIcc

/-- The actual density-difference source is continuously L1 in time.
Every integrability and time-continuity hypothesis is deduced from the
classical fields and the reference solution's W11 regularity. -/
theorem continuous {d : ℕ} {T σ : ℝ} {hT : 0 ≤ T}
    (sol₁ sol₀ : EAS.ClassicalInterval.Solution d T hT σ)
    (hr₀ : EAS.ClassicalDensityW11.Regular sol₀.fields) :
    EAS.L1Continuous (fun s y => EAS.ClassicalDensityDifferenceIntegral.source sol₁ sol₀ (s, y)) := by
  let ρ₁ := EAS.ClassicalDensityCharacteristics.density sol₁
  let ρ₀ := EAS.ClassicalDensityCharacteristics.density sol₀
  let u₁ := EAS.ClassicalDensityCharacteristics.velocity sol₁
  let u₀ := EAS.ClassicalDensityCharacteristics.velocity sol₀
  let Dρ₀ := EAS.ClassicalInterval.extend hT sol₀.fields.densityDeriv
  let Du₁ := EAS.ClassicalInterval.extend hT sol₁.fields.velocityDeriv
  let Du₀ := EAS.ClassicalInterval.extend hT sol₀.fields.velocityDeriv
  let v₁ : ℝ → (OriginSpace d →ᵇ ℝ) := fun s => (traceL d).compLeftContinuousBounded _ (Du₁ s)
  let v₀ : ℝ → (OriginSpace d →ᵇ ℝ) := fun s => (traceL d).compLeftContinuousBounded _ (Du₀ s)
  have hv₁ : Continuous v₁ := (traceL d).compLeftContinuousBounded _ |>.continuous.comp
    (EAS.ClassicalInterval.extend_continuous hT sol₁.fields.velocityDeriv_continuous)
  have hv₀ : Continuous v₀ := (traceL d).compLeftContinuousBounded _ |>.continuous.comp
    (EAS.ClassicalInterval.extend_continuous hT sol₀.fields.velocityDeriv_continuous)
  have hu₁ := EAS.ClassicalInterval.extend_continuous hT sol₁.fields.velocity_continuous
  have hu₀ := EAS.ClassicalInterval.extend_continuous hT sol₀.fields.velocity_continuous
  have hA := EAS.L1Bilinear.continuous (ContinuousLinearMap.mul ℝ ℝ)
    (fun s y => ρ₁ s y - ρ₀ s y) v₁ ((density sol₁).sub (density sol₀)) hv₁
  have hB := EAS.L1Bilinear.continuous (ContinuousLinearMap.apply ℝ ℝ).flip
    (fun s => Dρ₀ s) (fun s => u₁ s - u₀ s) (densityDerivative sol₀ hr₀) (hu₁.sub hu₀)
  have hC := EAS.L1Bilinear.continuous (ContinuousLinearMap.mul ℝ ℝ)
    (fun s => ρ₀ s) (fun s => v₁ s - v₀ s) (density sol₀) (hv₁.sub hv₀)
  convert (hA.neg.sub hB).sub hC using 1
  ext s y
  simp only [EAS.ClassicalDensityDifferenceIntegral.source, ContinuousLinearMap.mul_apply',
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.apply_apply,
    BoundedContinuousFunction.sub_apply, ContinuousLinearMap.compLeftContinuousBounded_apply,
    traceL_apply, EAS.ClassicalTrace.trace, EAS.ClassicalDensityCharacteristics.divergence,
    v₁, v₀, ρ₁, ρ₀, u₁, u₀, Dρ₀, Du₁, Du₀]

end EAS.ClassicalDensitySourceL1

#print axioms EAS.ClassicalDensitySourceL1.continuous
