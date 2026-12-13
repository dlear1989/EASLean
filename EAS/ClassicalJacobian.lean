import EAS.ClassicalDifferentiableFlow
import EAS.FlowDerivativeMatrix
import EAS.ClassicalVariationalDensity

namespace EAS.ClassicalJacobian

open MeasureTheory Set
open scoped Topology BigOperators BoundedContinuousFunction

/-- The actual constructed flow is differentiable in its initial particle,
its genuine derivative has the positive Liouville determinant, and density
is transported by that determinant. No variational solution, derivative,
Jacobian ODE or surjectivity is supplied as an extra hypothesis. -/
theorem exists_flow {d : ℕ} {T σ : ℝ} {hT : 0 ≤ T}
    (sol : EAS.ClassicalInterval.Solution d T hT σ) :
    ∃ X : ℝ → OriginSpace d → OriginSpace d,
      (∀ a, X 0 a = a) ∧
      (∀ a, ContinuousOn (fun s => X s a) (Icc 0 T)) ∧
      (∀ a s, s ∈ Icc 0 T → HasDerivWithinAt (fun r => X r a)
        (EAS.ClassicalDensityCharacteristics.velocity sol s (X s a)) (Icc 0 T) s) ∧
      (∀ a s, s ∈ Icc 0 T → DifferentiableAt ℝ (X s) a) ∧
      (∀ s ∈ Icc 0 T, Function.Bijective (X s)) ∧
      (∀ a t, t ∈ Icc 0 T →
        (EAS.FlowDerivativeMatrix.matrix (fderiv ℝ (X t) a)).det =
          Real.exp (∫ s in (0 : ℝ)..t, EAS.ClassicalDensityCharacteristics.divergence sol s (X s a))) ∧
      (∀ a t, t ∈ Icc 0 T →
        EAS.ClassicalDensityCharacteristics.density sol t (X t a) *
          (EAS.FlowDerivativeMatrix.matrix (fderiv ℝ (X t) a)).det =
            sol.fields.density ⟨0, le_rfl, hT⟩ a) ∧
      (∀ a t, t ∈ Icc 0 T → 0 < (EAS.FlowDerivativeMatrix.matrix (fderiv ℝ (X t) a)).det) := by
  obtain ⟨X, J, hX0, hXc, hXd, hFD, hJ0, hJc, hJd, honto⟩ :=
    EAS.ClassicalDifferentiableFlow.exists_flow sol
  let M (a : OriginSpace d) (s : ℝ) := EAS.FlowDerivativeMatrix.matrix (J a s)
  have hMc (a : OriginSpace d) : ContinuousOn (M a) (Icc 0 T) :=
    EAS.FlowDerivativeMatrix.matrix.continuous.comp_continuousOn (hJc a)
  have hM0 (a : OriginSpace d) : M a 0 = 1 := by
    simp only [M, hJ0, EAS.FlowDerivativeMatrix.matrix_id]
  have hDetD (a : OriginSpace d) (s : ℝ) (hs : s ∈ Ioo 0 T) :
      HasDerivAt (fun r => (M a r).det)
        (EAS.ClassicalDensityCharacteristics.divergence sol s (X s a) * (M a s).det) s := by
    have hj := (hJd a s ⟨hs.1.le, hs.2.le⟩).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
    exact EAS.FlowDerivativeMatrix.det_hasDerivAt hj
  have hdet (a : OriginSpace d) (t : ℝ) (ht : t ∈ Icc 0 T) :
      (M a t).det = Real.exp (∫ s in (0 : ℝ)..t,
        EAS.ClassicalDensityCharacteristics.divergence sol s (X s a)) := by
    have hdc : ContinuousOn (fun s => (M a s).det) (Icc 0 T) :=
      continuous_id.matrix_det.comp_continuousOn (hMc a)
    have hdiv : ContinuousOn (fun s => EAS.ClassicalDensityCharacteristics.divergence sol s (X s a)) (Icc 0 T) :=
      by
        have hc := EAS.ClassicalVariationalDensity.continuousOn_coefficient sol (fun s => X s a) (hXc a)
        have htrace : Continuous (fun A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ => A.trace) := continuous_id.matrix_trace
        simpa only [Function.comp_def, EAS.ClassicalVariationalDensity.trace_coefficient] using htrace.comp_continuousOn hc
    have he := EAS.density_along_flow hdc hdiv.neg
      (fun s hs => by simpa only [Pi.neg_apply, neg_neg] using hDetD a s hs) ht
    simpa only [hM0, Matrix.det_one, one_mul, Pi.neg_apply, intervalIntegral.integral_neg, neg_neg] using he
  refine ⟨X, hX0, hXc, hXd, (fun a s hs => (hFD a s hs).differentiableAt), honto, ?_, ?_, ?_⟩
  · intro a t ht
    rw [(hFD a t ht).fderiv]
    exact hdet a t ht
  · intro a t ht
    rw [(hFD a t ht).fderiv]
    rw [show (EAS.FlowDerivativeMatrix.matrix (J a t)).det = _ from hdet a t ht]
    rw [EAS.ClassicalDensityCharacteristics.density_along_characteristic sol (fun s => X s a) (hXc a)
      (fun s hs => (hXd a s ⟨hs.1.le, hs.2.le⟩).hasDerivAt (Icc_mem_nhds hs.1 hs.2)) ht]
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    simp only [hX0, EAS.ClassicalDensityCharacteristics.density,
      EAS.ClassicalInterval.extend_of_mem hT _ ⟨le_rfl, hT⟩]

  · intro a t ht
    rw [(hFD a t ht).fderiv]
    rw [show (EAS.FlowDerivativeMatrix.matrix (J a t)).det = _ from hdet a t ht]
    exact Real.exp_pos _

end EAS.ClassicalJacobian

#print axioms EAS.ClassicalJacobian.exists_flow
