import EASD.PhysicalDensityW11

open MeasureTheory EAS.MixedSobolev PDE EAS.HomogeneousInterpolation
open scoped InnerProductSpace Gradient Topology

namespace EAS.HomogeneousEmbedding
noncomputable section

/-- The trace of the real velocity Jacobian as a continuous linear map. -/
def densityTraceCLM {n : ℕ} : (Point n →L[ℝ] Point n) →L[ℝ] ℝ :=
  ∑ j : Fin n, (EuclideanSpace.proj j).comp
    (ContinuousLinearMap.apply ℝ (Point n) (EuclideanSpace.single j 1))

theorem densityTraceCLM_apply {n : ℕ} (L : Point n →L[ℝ] Point n) :
    densityTraceCLM L = ∑ j : Fin n, (L (EuclideanSpace.single j 1)) j := by
  simp [densityTraceCLM]

/-- Trace is bounded by the dimension times the true operator norm. -/
theorem densityTraceCLM_bound {n : ℕ} (L : Point n →L[ℝ] Point n) :
    |densityTraceCLM L| ≤ n*‖L‖ := by
  rw [densityTraceCLM_apply]
  calc
    _ ≤ ∑ j : Fin n, |(L (EuclideanSpace.single j 1)) j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin n, ‖L‖ := by
      apply Finset.sum_le_sum
      intro j _
      have hp := (EuclideanSpace.proj j : Point n →L[ℝ] ℝ).le_opNorm (L (EuclideanSpace.single j 1))
      have hl := L.le_opNorm (EuclideanSpace.single j 1)
      have hc := euclidean_projection_norm_le_one (n := n) j
      have hh := hp.trans (mul_le_of_le_one_left (norm_nonneg _) hc)
      change |(L (EuclideanSpace.single j 1)) j| ≤ ‖L (EuclideanSpace.single j 1)‖ at hh
      have he : ‖EuclideanSpace.single j (1 : ℝ)‖ = 1 := by simp
      rw [he, mul_one] at hl
      exact hh.trans hl
    _ = _ := by simp

/-- Divergence is the trace of the actual Frechet derivative. -/
theorem density_divergence_eq_trace {n : ℕ} (U : Point n → Point n) (x : Point n)
    (hU : DifferentiableAt ℝ U x) : PDE.divergence U x = densityTraceCLM (fderiv ℝ U x) := by
  rw [densityTraceCLM_apply]
  apply Finset.sum_congr rfl
  intro j _
  exact (density_vector_fderiv_apply hU (EuclideanSpace.single j 1) j).symm

/-- The physical divergence gradient is bounded by the true Hessian norm. -/
theorem density_gradient_divergence_bound {n : ℕ} {U : Point n → Point n} {x : Point n}
    (hU : ContDiffAt ℝ 2 U x) :
    ‖gradient (PDE.divergence U) x‖ ≤ n*‖iteratedFDeriv ℝ 2 U x‖ := by
  have htrace : ‖densityTraceCLM (n := n)‖ ≤ n := by
    apply ContinuousLinearMap.opNorm_le_bound _ (Nat.cast_nonneg n)
    intro L
    simpa only [Real.norm_eq_abs] using densityTraceCLM_bound L
  have he : PDE.divergence U =ᶠ[nhds x] fun y => densityTraceCLM (fderiv ℝ U y) := by
    filter_upwards [hU.eventually (by norm_num)] with y hy
    exact density_divergence_eq_trace U y (hy.differentiableAt (by norm_num))
  have hd := (hU.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hh := (densityTraceCLM (n := n)).hasFDerivAt.comp x hd.hasFDerivAt
  have hn : ‖gradient (PDE.divergence U) x‖ = ‖fderiv ℝ (PDE.divergence U) x‖ := by
    rw [← toDual_gradient (𝕜 := ℝ), (InnerProductSpace.toDual ℝ (Point n)).norm_map]
  change HasFDerivAt (fun y => densityTraceCLM (fderiv ℝ U y)) _ x at hh
  rw [hn, he.fderiv_eq, hh.fderiv]
  calc
    _ ≤ ‖densityTraceCLM (n := n)‖*‖fderiv ℝ (fderiv ℝ U) x‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ n*‖fderiv ℝ (fderiv ℝ U) x‖ := mul_le_mul_of_nonneg_right htrace (fderiv ℝ (fderiv ℝ U) x).opNorm_nonneg
    _ = _ := by rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]

end
end EAS.HomogeneousEmbedding

#print axioms EAS.HomogeneousEmbedding.densityTraceCLM_apply
#print axioms EAS.HomogeneousEmbedding.densityTraceCLM_bound
#print axioms EAS.HomogeneousEmbedding.density_divergence_eq_trace
#print axioms EAS.HomogeneousEmbedding.density_gradient_divergence_bound
