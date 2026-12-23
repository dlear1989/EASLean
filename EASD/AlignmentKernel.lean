import EASD.WeakVelocityEnergy
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Integral

open MeasureTheory Metric Set
namespace EAS.HomogeneousInterpolation
noncomputable section

def nearKernel {n : ℕ} (σ : ℝ) : Point n → ℝ :=
  (ball (0 : Point n) 1).indicator (fun z => ‖z‖ ^ (-σ))

theorem nearKernel_integrable {n : ℕ} [NeZero n] {σ : ℝ} (hd : σ < n) :
    Integrable (nearKernel (n := n) σ) := by
  apply (integrable_indicator_iff measurableSet_ball).mpr
  apply (integrableOn_fun_norm_addHaar (E := Point n) volume
    (f := fun r : ℝ => r ^ (-σ)) (r := 1)).2
  have hn : (↑(n - 1) : ℝ) = n - (1 : ℝ) := Nat.cast_sub NeZero.one_le
  have he : -1 < (↑(n - 1) : ℝ) - σ := by linarith
  apply ((intervalIntegral.integrableOn_Ioo_rpow_iff
    (s := (↑(n - 1) : ℝ) - σ) (t := 1) zero_lt_one).2 he).congr_fun _ measurableSet_Ioo
  intro r hr
  simp only [Point, finrank_euclideanSpace_fin, smul_eq_mul, sub_eq_add_neg,
    Real.rpow_add hr.1, Real.rpow_natCast]

def alignmentIntegrand {n : ℕ} (σ : ℝ) (ρ : Point n → ℝ) (u : Point n → Point n)
    (x y : Point n) := (‖x-y‖ ^ (-σ) * ρ y) • (u y - u x)

/-- Distance-one decomposition, also valid for signed densities. -/
theorem alignment_majorant {n : ℕ} {σ M V : ℝ} (hs : 0 ≤ σ)
    {ρ : Point n → ℝ} {u : Point n → Point n}
    (hr : ∀ y, |ρ y| ≤ M) (hu : ∀ y, ‖u y‖ ≤ V) (x y : Point n) :
    ‖alignmentIntegrand σ ρ u x y‖ ≤ (M * nearKernel σ (x-y) + |ρ y|) * (2*V) := by
  have hp := Real.rpow_nonneg (norm_nonneg (x-y)) (-σ)
  rw [alignmentIntegrand, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hp]
  have hb : ‖u y-u x‖ ≤ 2*V := by
    linarith only [norm_sub_le (u y) (u x), hu y, hu x]
  refine mul_le_mul_of_nonneg_left hb (mul_nonneg hp (abs_nonneg _)) |>.trans
    (mul_le_mul_of_nonneg_right ?_ ((norm_nonneg _).trans hb))
  unfold nearKernel
  by_cases h : x-y ∈ ball (0 : Point n) 1
  · rw [indicator_of_mem h]
    exact (mul_le_mul_of_nonneg_left (hr y) hp).trans
      (by rw [mul_comm]; exact le_add_of_nonneg_right (abs_nonneg _))
  · rw [indicator_of_notMem h, mul_zero, zero_add]
    have hz : 1 ≤ ‖x-y‖ := by simpa [mem_ball, dist_zero_right] using h
    exact mul_le_of_le_one_left (abs_nonneg _)
      (Real.rpow_le_one_of_one_le_of_nonpos hz (neg_nonpos.mpr hs))

theorem alignment_zero {n : ℕ} [NeZero n] {σ M V : ℝ} (hs : 0 < σ) (hd : σ < n)
    {ρ : Point n → ℝ} {u : Point n → Point n}
    (hi : Integrable ρ) (hr : ∀ y, |ρ y| ≤ M) (hc : Continuous u)
    (hu : ∀ y, ‖u y‖ ≤ V) (x : Point n) :
    Integrable (alignmentIntegrand σ ρ u x) ∧
    ‖∫ y, alignmentIntegrand σ ρ u x y‖ ≤
      (M * (∫ z : Point n, nearKernel σ z) + ∫ y, |ρ y|) * (2*V) := by
  have hk := nearKernel_integrable hd
  have hm := (((hk.comp_sub_left x).const_mul M).add hi.abs).mul_const (2*V)
  have ha : Integrable (alignmentIntegrand σ ρ u x) := by
    apply hm.mono'
    · unfold alignmentIntegrand
      exact (((measurable_const.sub measurable_id).norm.pow_const (-σ)).aestronglyMeasurable.mul
        hi.aestronglyMeasurable).smul (hc.sub continuous_const).aestronglyMeasurable
    · exact Filter.Eventually.of_forall (alignment_majorant hs.le hr hu x)
  refine ⟨ha, (norm_integral_le_integral_norm _).trans ?_⟩
  have hb := integral_mono ha.norm hm (alignment_majorant hs.le hr hu x)
  simp only [Pi.add_apply, integral_mul_const, integral_add ((hk.comp_sub_left x).const_mul M) hi.abs,
    integral_const_mul, integral_sub_left_eq_self] at hb
  exact hb

end
end EAS.HomogeneousInterpolation
#print axioms EAS.HomogeneousInterpolation.nearKernel_integrable
#print axioms EAS.HomogeneousInterpolation.alignment_majorant
#print axioms EAS.HomogeneousInterpolation.alignment_zero
