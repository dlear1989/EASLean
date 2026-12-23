import EASD.AlignmentNear

open MeasureTheory Metric Set SobolevSpace.Approximation
namespace EAS.HomogeneousInterpolation
noncomputable section
variable {n : ℕ} [NeZero n] {σ : ℝ}

def smoothFar (σ : ℝ) (z : Point n) := (1 - radialCutoff 1 z) * ‖z‖ ^ (-σ)

omit [NeZero n] in
theorem smoothFar_bound (hs : 0 ≤ σ) (z : Point n) : |smoothFar σ z| ≤ 1 := by
  unfold smoothFar
  by_cases h : ‖z‖ ≤ 1
  · rw [radialCutoff_eq_one zero_lt_one h]
    simp
  obtain ⟨hl,hu⟩ := radialCutoff_mem_Icc 1 z
  have hn := sub_nonneg.mpr hu
  rw [abs_of_nonneg (mul_nonneg hn (Real.rpow_nonneg (norm_nonneg _) _))]
  exact (mul_le_of_le_one_left (Real.rpow_nonneg (norm_nonneg z) (-σ)) (sub_le_self 1 hl)).trans
    (Real.rpow_le_one_of_one_le_of_nonpos (le_of_not_ge h) (neg_nonpos.mpr hs))

def kernelForce (K ρ : Point n → ℝ) (u : Point n → Point n) (x y : Point n) :=
  (K (x-y) * ρ y) • (u y - u x)

omit [NeZero n] in
theorem far_force_zero {V : ℝ} (hs : 0 ≤ σ)
    {ρ : Point n → ℝ} {u : Point n → Point n}
    (hi : Integrable ρ) (hc : Continuous u) (hu : ∀ y, ‖u y‖ ≤ V) (x : Point n) :
    Integrable (kernelForce (smoothFar σ) ρ u x) ∧
    ‖∫ y, kernelForce (smoothFar σ) ρ u x y‖ ≤ (∫ y, |ρ y|) * (2*V) := by
  have hk : Measurable (smoothFar (n := n) σ) :=
    (measurable_const.sub (radialCutoff_contDiff _).continuous.measurable).mul
      (measurable_id.norm.pow_const _)
  have he (y : Point n) : ‖kernelForce (smoothFar σ) ρ u x y‖ ≤ |ρ y| * (2*V) := by
    rw [kernelForce, norm_smul, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (mul_le_of_le_one_left (abs_nonneg _) (smoothFar_bound hs _))
      (by linarith only [norm_sub_le (u y) (u x), hu y, hu x]) (norm_nonneg _) (abs_nonneg _)
  have hb := hi.abs.mul_const (2*V)
  have ha : Integrable (kernelForce (smoothFar σ) ρ u x) := by
    apply hb.mono' _ (Filter.Eventually.of_forall he)
    exact ((hk.comp (measurable_const.sub measurable_id)).aestronglyMeasurable.mul
      hi.aestronglyMeasurable).smul (hc.sub continuous_const).aestronglyMeasurable
  refine ⟨ha, (norm_integral_le_integral_norm _).trans ?_⟩
  rw [← integral_mul_const]
  exact integral_mono ha.norm hb he

theorem physical_alignment_split {M V : ℝ} (hs : 0 < σ) (hd : σ < n)
    {ρ : Point n → ℝ} {u : Point n → Point n}
    (hi : Integrable ρ) (hr : ∀ y, |ρ y| ≤ M) (hc : Continuous u)
    (hu : ∀ y, ‖u y‖ ≤ V) (x : Point n) :
    Integrable (kernelForce (smoothNear σ) ρ u x) ∧
    (∫ y, alignmentIntegrand σ ρ u x y) =
      (∫ y, kernelForce (smoothNear σ) ρ u x y) + ∫ y, kernelForce (smoothFar σ) ρ u x y := by
  have hf := (far_force_zero hs.le hi hc hu x).1
  have ha := (alignment_zero hs hd hi hr hc hu x).1
  have he : kernelForce (smoothNear σ) ρ u x =
      alignmentIntegrand σ ρ u x - kernelForce (smoothFar σ) ρ u x := by
    funext y
    rw [Pi.sub_apply, kernelForce, kernelForce, alignmentIntegrand, ← sub_smul]
    unfold smoothNear smoothFar
    congr 1
    ring
  rw [he]
  refine ⟨ha.sub hf, ?_⟩
  simp only [Pi.sub_apply, integral_sub ha hf, sub_add_cancel]

end
end EAS.HomogeneousInterpolation
#print axioms EAS.HomogeneousInterpolation.smoothFar_bound
#print axioms EAS.HomogeneousInterpolation.far_force_zero
#print axioms EAS.HomogeneousInterpolation.physical_alignment_split
