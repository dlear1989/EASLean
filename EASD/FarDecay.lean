import EASD.FarScaling

open MeasureTheory Metric Set SobolevSpace.Approximation PDE
open scoped Topology
namespace EAS.HomogeneousInterpolation
noncomputable section
variable {n : ℕ} {σ : ℝ}

theorem far_decay (σ : ℝ) (a : List (Fin n)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Point n, 2 < ‖x‖ →
      ‖iteratedPartialDeriv a (smoothFar σ) x‖ ≤ C * ‖x‖ ^ (-σ - a.length) := by
  let p := -σ - (a.length : ℝ)
  have hc := (contDiff_top_iteratedPartialDeriv (far_smooth (n := n) σ) a).continuous
  obtain ⟨B,hB⟩ := (isCompact_sphere (0 : Point n) 3).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨|B| / (3:ℝ)^p, by positivity, fun x hx => ?_⟩
  let t := ‖x‖ / 3
  have ht : 0 < t := by unfold t; linarith
  let z := t⁻¹ • x
  have hz : ‖z‖ = 3 := by
    rw [show z = t⁻¹ • x from rfl, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le)]
    rw [← div_eq_inv_mul, div_eq_iff ht.ne']
    unfold t
    ring
  have he : t • z = x := smul_inv_smul₀ ht.ne' x
  have hg := far_scale σ a ht (show 2 < ‖z‖ by rw [hz]; norm_num)
    (show 2 < ‖t • z‖ by rwa [he])
  rw [he] at hg
  rw [hg, norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg ht.le _)]
  have hb := (hB z (by simpa [mem_sphere] using hz)).trans (le_abs_self B)
  apply (mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg ht.le p)).trans
  unfold t
  rw [Real.div_rpow (norm_nonneg _) (by norm_num)]
  unfold p
  exact le_of_eq (by ring)

theorem radial_tail_integrable [NeZero n] {p : ℝ} (hp : p < -(n : ℝ)) :
    Integrable (fun x : Point n => (Ioi (2:ℝ)).indicator (fun r => r ^ p) ‖x‖) := by
  apply (integrable_fun_norm_addHaar (E := Point n) volume
    (f := (Ioi (2:ℝ)).indicator (fun r => r ^ p))).2
  have hn : (↑(n - 1) : ℝ) = n - (1:ℝ) := Nat.cast_sub NeZero.one_le
  have hh : (↑(n-1) : ℝ) + p < -1 := by linarith
  have hi := (integrable_indicator_iff measurableSet_Ioi).mpr
    (integrableOn_Ioi_rpow_of_lt hh (by norm_num : (0:ℝ) < 2))
  apply hi.integrableOn.congr_fun _ measurableSet_Ioi
  intro r hr
  dsimp only
  by_cases h : r ∈ Ioi (2:ℝ)
  · rw [indicator_of_mem h, indicator_of_mem h, Real.rpow_add (show 0 < r from hr)]
    simp [Point, smul_eq_mul]
  · rw [indicator_of_notMem h, indicator_of_notMem h, smul_zero]

end
end EAS.HomogeneousInterpolation
#print axioms EAS.HomogeneousInterpolation.far_decay
#print axioms EAS.HomogeneousInterpolation.radial_tail_integrable
