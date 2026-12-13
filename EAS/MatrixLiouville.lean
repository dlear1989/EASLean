import EAS.DensityFlow

namespace EAS.MatrixLiouville

open MeasureTheory Set
open scoped Topology BigOperators

/-- The determinant as a continuous multilinear function of its rows. -/
noncomputable def determinant {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ContinuousMultilinearMap ℝ (fun _ : ι => ι → ℝ) ℝ where
  toMultilinearMap := Matrix.detRowAlternating.toMultilinearMap
  cont := continuous_id.matrix_det

/-- Jacobi's formula in the form needed for a variational equation.
It holds even at singular matrices and therefore assumes no invertibility. -/
theorem det_hasDerivAt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : ℝ → Matrix ι ι ℝ} {A : Matrix ι ι ℝ} {t : ℝ}
    (hM : HasDerivAt M (A * M t) t) :
    HasDerivAt (fun s => (M s).det) (A.trace * (M t).det) t := by
  have h := (determinant (ι := ι)).hasFDerivAt (M t) |>.comp_hasDerivAt t hM
  have he : (determinant (ι := ι)).linearDeriv (M t) (A * M t) =
      A.trace * (M t).det := by
    erw [ContinuousMultilinearMap.linearDeriv_apply]
    change (∑ i, (Matrix.updateRow (M t) i ((A * M t) i)).det) = _
    have hrow (i : ι) : (A * M t) i = ∑ j, A i j • M t j := by
      ext k
      simp only [Matrix.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    simp_rw [hrow, Matrix.det_updateRow_sum, smul_eq_mul]
    exact (Finset.sum_mul ..).symm
  rw [he] at h
  exact h

/-- Liouville's exponential formula for any genuine matrix curve solving
M'=A*M and starting at identity. The next flow step must identify this
curve with the derivative in the initial particle. -/
theorem det_eq_exp_integral {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : ℝ} {M A : ℝ → Matrix ι ι ℝ}
    (hM : ContinuousOn M (Icc 0 T)) (hA : ContinuousOn A (Icc 0 T))
    (hinit : M 0 = 1)
    (hd : ∀ s ∈ Ioo 0 T, HasDerivAt M (A s * M s) s)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    (M t).det = Real.exp (∫ s in (0 : ℝ)..t, (A s).trace) := by
  have hc : ContinuousOn (fun s => (M s).det) (Icc 0 T) := continuous_id.matrix_det.comp_continuousOn hM
  have htrace : ContinuousOn (fun s => (A s).trace) (Icc 0 T) := by
    exact continuous_id.matrix_trace.comp_continuousOn hA
  have he := EAS.density_along_flow hc htrace.neg
    (fun s hs => by simpa only [Pi.neg_apply, neg_neg] using det_hasDerivAt (hd s hs)) ht
  simpa only [hinit, Matrix.det_one, one_mul, Pi.neg_apply, intervalIntegral.integral_neg, neg_neg] using he

end EAS.MatrixLiouville

#print axioms EAS.MatrixLiouville.det_hasDerivAt
#print axioms EAS.MatrixLiouville.det_eq_exp_integral
