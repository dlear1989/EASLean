import EAS.OriginDensityCutoffs

namespace EAS.OriginDensityTest

open MeasureTheory Set Metric Filter
open scoped Topology ContDiff NNReal RealInnerProductSpace

noncomputable def test {d : ℕ} {ε R : ℝ} (he : 0 < ε) (hR : 0 < R)
    (σ : ℝ) (y : OriginSpace d) : ℝ :=
  EAS.cutoffPair he hR y * ‖y‖ ^ (-σ)

theorem kernel_smooth {d : ℕ} {ε : ℝ} (he : 0 < ε) (σ : ℝ) :
    ContDiff ℝ ∞ (EAS.RegularizedKernel.kernel (d := d) ε σ) := by
  apply contDiff_iff_contDiffAt.mpr
  intro y
  by_cases hy : y = 0
  · subst y
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [ball_mem_nhds (0 : OriginSpace d) he] with z hz
    exact EAS.RegularizedKernel.kernel_inner he σ (by
      exact (by simpa only [mem_ball, dist_zero_right] using hz : ‖z‖ < ε).le)
  · exact (EAS.AlignmentCutoffs.cutoff_smooth ε).contDiffAt.mul
      ((Real.contDiffAt_rpow_const_of_ne (norm_ne_zero_iff.mpr hy)).comp y
        (contDiffAt_norm ℝ hy))

theorem test_eq {d : ℕ} {ε R : ℝ} (he : 0 < ε) (hR : 0 < R) (σ : ℝ) :
    test (d := d) he hR σ = fun y =>
      EAS.RegularizedKernel.kernel ε σ y * EAS.originBump (OriginSpace d) hR y := by
  funext y
  simp only [test, EAS.cutoffPair, EAS.RegularizedKernel.kernel,
    EAS.OriginDensityCutoffs.cutoff_eq he]
  ring

/-- The singular density test is genuinely smooth, including at the origin. -/
theorem test_smooth {d : ℕ} {ε R : ℝ} (he : 0 < ε) (hR : 0 < R) (σ : ℝ) :
    ContDiff ℝ ∞ (test (d := d) he hR σ) := by
  rw [test_eq]
  exact (kernel_smooth he σ).mul (EAS.originBump (OriginSpace d) hR).contDiff

theorem test_compact {d : ℕ} {ε R : ℝ} (he : 0 < ε) (hR : 0 < R) (σ : ℝ) :
    HasCompactSupport (test (d := d) he hR σ) := by
  rw [test_eq]
  exact (EAS.originBump (OriginSpace d) hR).hasCompactSupport.mul_left

/-- Explicit derivative of the tested weight, with both cutoff terms. -/
theorem derivative_apply {d : ℕ} {ε R : ℝ} (he : 0 < ε) (hR : 0 < R)
    (σ : ℝ) (y v : OriginSpace d) :
    fderiv ℝ (test he hR σ) y v =
      EAS.AlignmentCutoffs.cutoffDeriv ε y v *
        (1 - EAS.AlignmentCutoffs.cutoff R y) * ‖y‖ ^ (-σ) -
      EAS.AlignmentCutoffs.cutoff ε y *
        EAS.AlignmentCutoffs.cutoffDeriv R y v * ‖y‖ ^ (-σ) -
      σ * EAS.cutoffPair he hR y * ⟪y, v⟫ / ‖y‖ ^ (σ + 2) := by
  let f : ℝ → OriginSpace d := fun s => y + s • v
  have hf : HasDerivAt f v 0 := by
    convert (hasDerivAt_const (0 : ℝ) y).add
      ((hasDerivAt_id (0 : ℝ)).smul_const v) using 1 <;>
      simp only [f, id_eq, one_smul, zero_add]
    ext s k
    rfl
  have hf0 : f 0 = y := by simp [f]
  have hk := EAS.RegularizedKernel.along_curve (σ := σ) he hf
  have ho := ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub
    ((EAS.AlignmentCutoffs.cutoff_hasFDerivAt R (f 0)).comp_hasDerivAt 0 hf))
  have h := hk.mul ho
  have heq : (fun s => EAS.RegularizedKernel.kernel ε σ (f s) *
      (1 - EAS.AlignmentCutoffs.cutoff R (f s))) = fun s => test he hR σ (f s) := by
    funext s
    simp only [test, EAS.RegularizedKernel.kernel, EAS.cutoffPair,
      EAS.OriginDensityCutoffs.cutoff_eq he,
      EAS.OriginDensityCutoffs.cutoff_eq hR]
    ring
  change HasDerivAt (fun s => EAS.RegularizedKernel.kernel ε σ (f s) *
    (1 - EAS.AlignmentCutoffs.cutoff R (f s))) _ 0 at h
  rw [heq, hf0] at h
  have hd := ((test_smooth he hR σ).differentiable (by simp) (f 0)).hasFDerivAt.comp_hasDerivAt 0 hf
  rw [hf0] at hd
  have hu := hd.unique h
  rw [hu]
  simp only [Pi.sub_apply, Function.comp_apply, hf0,
    EAS.RegularizedKernel.directionalDerivative, EAS.RegularizedKernel.kernel,
    EAS.cutoffPair, EAS.OriginDensityCutoffs.cutoff_eq he,
    EAS.OriginDensityCutoffs.cutoff_eq hR]
  ring

/-- The weak continuity equation tested with ψ has exactly the physical
main flux plus the two concrete cutoff errors estimated separately. -/
theorem flux_decomposition {d : ℕ} {ε R : ℝ} (he : 0 < ε) (hR : 0 < R)
    (σ : ℝ) (ρ : OriginSpace d → ℝ) (u : OriginSpace d → OriginSpace d)
    (y : OriginSpace d) :
    fderiv ℝ (test he hR σ) y (u y) * ρ y =
      EAS.cutoffPair he hR y * (-σ * ⟪y, u y⟫ * ρ y / ‖y‖ ^ (σ + 2)) +
      EAS.OriginDensityCutoffs.innerError ε R σ ρ u y +
      EAS.OriginDensityCutoffs.outerError ε R σ ρ u y := by
  rw [derivative_apply]
  dsimp only [EAS.OriginDensityCutoffs.innerError, EAS.OriginDensityCutoffs.outerError]
  ring

end EAS.OriginDensityTest

#print axioms EAS.OriginDensityTest.test_smooth
#print axioms EAS.OriginDensityTest.test_compact
#print axioms EAS.OriginDensityTest.flux_decomposition
