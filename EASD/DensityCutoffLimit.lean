import EASD.DensityCutoffTime

open MeasureTheory EAS.MixedSobolev Filter
open scoped ENNReal Topology

namespace EAS.HomogeneousEmbedding
noncomputable section

/-- Removing the radial cutoff in the time-integrated estimate. E k is the
cutoff energy, X the full energy, and a k,b k are the derivative cutoff errors.
All convergence and domination are explicit; no cutoff-free inequality is assumed. -/
theorem density_cutoff_time_limit {E : ℕ → ℝ → ℝ} {X A B N M : ℝ → ℝ}
    {a b : ℕ → ℝ} {s₀ T ε Ka Kb : ℝ}
    (horder : s₀ ≤ T)
    (hX : ContinuousOn X (Set.Icc s₀ T)) (hA : ContinuousOn A (Set.Icc s₀ T))
    (hB : ContinuousOn B (Set.Icc s₀ T)) (hN : ContinuousOn N (Set.Icc s₀ T))
    (hM : ContinuousOn M (Set.Icc s₀ T))
    (hE : ∀ k, ContinuousOn (E k) (Set.Icc s₀ T))
    (hA0 : ∀ s ∈ Set.Icc s₀ T, 0 ≤ A s) (hB0 : ∀ s ∈ Set.Icc s₀ T, 0 ≤ B s)
    (hN0 : ∀ s ∈ Set.Icc s₀ T, 0 ≤ N s) (hM0 : ∀ s ∈ Set.Icc s₀ T, 0 ≤ M s)
    (hX0 : ∀ s ∈ Set.Icc s₀ T, 0 ≤ X s) (hε : 0 ≤ ε)
    (hEb : ∀ k s, s ∈ Set.Icc s₀ T → 0 ≤ E k s ∧ E k s ≤ X s)
    (ha : ∀ k, 0 ≤ a k ∧ a k ≤ Ka) (hb : ∀ k, 0 ≤ b k ∧ b k ≤ Kb)
    (halim : Tendsto a atTop (nhds 0)) (hblim : Tendsto b atTop (nhds 0))
    (hElim : ∀ s ∈ Set.Icc s₀ T, Tendsto (fun k => E k s) atTop (nhds (X s)))
    (hcut : ∀ k, E k T ≤ E k s₀ + ∫ s in Set.Icc s₀ T,
      A s*E k s+B s*N s+(a k*M s+ε*b k)*X s) :
    X T ≤ X s₀ + ∫ s in Set.Icc s₀ T, A s*X s+B s*N s := by
  have hdom : IntegrableOn (fun s => A s*X s+B s*N s+(Ka*M s+ε*Kb)*X s) (Set.Icc s₀ T) (volume : Measure ℝ) :=
    (((hA.mul hX).add (hB.mul hN)).add
    (((continuousOn_const.mul hM).add continuousOn_const).mul hX)).integrableOn_Icc
  have hI : Tendsto (fun k => ∫ s in Set.Icc s₀ T,
      A s*E k s+B s*N s+(a k*M s+ε*b k)*X s) atTop
      (nhds (∫ s in Set.Icc s₀ T, A s*X s+B s*N s)) := by
    apply tendsto_integral_of_dominated_convergence
      (fun s => A s*X s+B s*N s+(Ka*M s+ε*Kb)*X s)
    · intro k
      exact (((hA.mul (hE k)).add (hB.mul hN)).add
        (((continuousOn_const.mul hM).add continuousOn_const).mul hX)).aestronglyMeasurable measurableSet_Icc
    · exact hdom
    · intro k
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      have hfirst := mul_nonneg (hA0 s hs) (hEb k s hs).1
      have hsecond := mul_nonneg (hB0 s hs) (hN0 s hs)
      have hthird := mul_nonneg (add_nonneg (mul_nonneg (ha k).1 (hM0 s hs)) (mul_nonneg hε (hb k).1)) (hX0 s hs)
      rw [Real.norm_eq_abs, abs_of_nonneg (add_nonneg (add_nonneg hfirst hsecond) hthird)]
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hEb k s hs).2 (hA0 s hs)) le_rfl)
        (mul_le_mul_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_right (ha k).2 (hM0 s hs))
          (mul_le_mul_of_nonneg_left (hb k).2 hε)) (hX0 s hs))
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      have h1 := ((hElim s hs).const_mul (A s)).add_const (B s*N s)
      have h2 := ((halim.mul_const (M s)).add (hblim.const_mul ε)).mul_const (X s)
      simpa only [zero_mul, mul_zero, add_zero, zero_add] using h1.add h2
  exact le_of_tendsto_of_tendsto (hElim T ⟨horder, le_rfl⟩) ((hElim s₀ ⟨le_rfl, horder⟩).add hI)
    (Eventually.of_forall hcut)

end
end EAS.HomogeneousEmbedding

#print axioms EAS.HomogeneousEmbedding.density_cutoff_time_limit
