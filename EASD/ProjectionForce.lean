import EASD.PenaltyComparison
import EASD.PhysicalAlignmentHigh
open MeasureTheory EAS.HomogeneousInterpolation
open Set Metric PDE
open Filter Topology
open scoped Laplacian InnerProductSpace
namespace EAS.Viscous
noncomputable section
variable {n : ℕ} {T : ℝ}

/-- Nonnegative densities control the projected force by the gap to any
upper bound of that projection. The constant only uses density norms. -/
theorem projection_force [NeZero n] {σ M V S : ℝ} (hs : 0 < σ) (hd : σ < n)
    {ρ : Point n → ℝ} {u : Point n → Point n}
    (hi : Integrable ρ) (hr : ∀ y, |ρ y| ≤ M) (hp : ∀ y, 0 ≤ ρ y)
    (hc : Continuous u) (hu : ∀ y, ‖u y‖ ≤ V) (x : Point n)
    (l : Point n →L[ℝ] ℝ) (hS : ∀ y, l (u y) ≤ S) :
    l (physicalAlignment σ ρ u x) ≤
      (M * (∫ z : Point n, nearKernel σ z) + ∫ y, |ρ y|) * (S - l (u x)) := by
  have hk := nearKernel_integrable hd
  have hm := (((hk.comp_sub_left x).const_mul M).add hi.abs).mul_const (S - l (u x))
  have ha := (alignment_zero hs hd hi hr hc hu x).1
  unfold physicalAlignment
  rw [← l.integral_comp_comm ha]
  have h : ∀ y, l (alignmentIntegrand σ ρ u x y) ≤
      (M * nearKernel σ (x-y) + |ρ y|) * (S - l (u x)) := by
    intro y
    have hpos := Real.rpow_nonneg (norm_nonneg (x-y)) (-σ)
    rw [alignmentIntegrand, map_smul, smul_eq_mul, map_sub]
    refine (mul_le_mul_of_nonneg_left (sub_le_sub (hS y) (le_refl (l (u x))))
      (mul_nonneg hpos (hp y))).trans (mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr (hS x)))
    unfold nearKernel
    by_cases h : x-y ∈ ball (0 : Point n) 1
    · rw [indicator_of_mem h]
      exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hr y)) hpos).trans
        (by rw [mul_comm]; exact le_add_of_nonneg_right (abs_nonneg _))
    · rw [indicator_of_notMem h, mul_zero, zero_add]
      have h1 : 1 ≤ ‖x-y‖ := by simpa [mem_ball, dist_zero_right] using h
      exact (mul_le_of_le_one_left (hp y)
        (Real.rpow_le_one_of_one_le_of_nonpos h1 (neg_nonpos.mpr hs.le))).trans (le_abs_self _)
  have he := integral_mono (l.integrable_comp ha) hm h
  simp only [Pi.add_apply, integral_mul_const, integral_add ((hk.comp_sub_left x).const_mul M) hi.abs,
    integral_const_mul, integral_sub_left_eq_self] at he
  exact he

end
end EAS.Viscous
#print axioms EAS.Viscous.projection_force
