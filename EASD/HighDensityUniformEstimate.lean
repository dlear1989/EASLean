import EASD.HighDensityEndpoints

open MeasureTheory SobolevSpace SobolevSpace.GraphSpace EAS.MixedSobolev
open EAS.HomogeneousInterpolation
open scoped ENNReal Sobolev

namespace EAS.HomogeneousEmbedding
noncomputable section

/-- The complete inhomogeneous density commutator estimate for Hm coefficients:
all orders from zero to m, one uniform constant, and a distributional identity
for every compact smooth test. This applies to the actual high-frequency graph. -/
theorem high_density_uniform_estimate {n k : ℕ} [NeZero n] (hk : (n : ℝ) < 2 * k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (H R : W^{k+1,2}(ℝ^n)) (α : List (Fin n)), α.length ≤ k+1 →
      ∀ j : Fin n, ∃ W : Lp ℝ 2 (volume : Measure (Point n)),
        (∀ φ : Test n, testPairing 2 φ W = highDensityTransportTest hk H R α j φ) ∧
        ‖W‖ ≤ C * (densityGradientSize hk H * ‖R‖ + densityGradientSize hk R * ‖H‖) := by
  classical
  have hex (d : Fin (k+2)) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (H R : W^{k+1,2}(ℝ^n))
      (α : List (Fin n)), α.length = d.val → ∀ j : Fin n,
      ∃ W : Lp ℝ 2 (volume : Measure (Point n)),
        (∀ φ : Test n, testPairing 2 φ W = highDensityTransportTest hk H R α j φ) ∧
        ‖W‖ ≤ C * (densityGradientSize hk H * ‖R‖ + densityGradientSize hk R * ‖H‖) := by
    by_cases hz : d.val = 0
    · refine ⟨0, le_rfl, fun H R α hα j => ?_⟩
      have ha : α = [] := List.length_eq_zero_iff.mp (hα.trans hz)
      subst α
      exact ⟨0, fun φ => highDensityZero_test hk j H R φ, by simp⟩
    by_cases ho : d.val = 1
    · refine ⟨1, zero_le_one, fun H R α hα j => ?_⟩
      obtain ⟨i, rfl⟩ := List.length_eq_one_iff.mp (hα.trans ho)
      refine ⟨highDensityFirst hk i j H R, fun φ => highDensityFirst_test hk i j H R φ, ?_⟩
      rw [one_mul]
      apply (highDensityFirst_bound hk i j H R).trans
      exact le_add_of_nonneg_right (mul_nonneg
        (show 0 ≤ densityGradientSize hk R from Finset.sum_nonneg (fun _ _ => norm_nonneg _)) (norm_nonneg H))
    have hp : 0 < d.val - 1 := by omega
    have hs : d.val - 1 ≤ k := by have := d.isLt; omega
    obtain ⟨C, hC, hb⟩ := highDensityWord_bound hk hp hs
    refine ⟨C, hC, fun H R α hα j => ?_⟩
    have hl : α.length = (d.val - 1) + 1 := by omega
    exact ⟨highDensityWord hk hp hs α j H R,
      fun φ => highDensityWord_test hk hp hs H R α hl j φ, hb H R α hl j⟩
  choose C hC hb using hex
  refine ⟨∑ d : Fin (k+2), C d, Finset.sum_nonneg (fun d _ => hC d), fun H R α hα j => ?_⟩
  let d : Fin (k+2) := ⟨α.length, by omega⟩
  obtain ⟨W, hw, hn⟩ := hb d H R α rfl j
  refine ⟨W, hw, hn.trans ?_⟩
  apply mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (s := Finset.univ) (fun d _ => hC d) (Finset.mem_univ d))
  exact add_nonneg
    (mul_nonneg (Finset.sum_nonneg (fun _ _ => norm_nonneg _)) (norm_nonneg R))
    (mul_nonneg (Finset.sum_nonneg (fun _ _ => norm_nonneg _)) (norm_nonneg H))

end
end EAS.HomogeneousEmbedding

#print axioms EAS.HomogeneousEmbedding.high_density_uniform_estimate
