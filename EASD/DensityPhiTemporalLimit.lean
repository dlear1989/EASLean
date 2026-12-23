import EASD.DensityPhiL1Continuity

open MeasureTheory EAS.MixedSobolev Filter
open scoped ENNReal Topology

namespace EAS.HomogeneousEmbedding
noncomputable section

/-- The temporal dominated-convergence step for the Phi inequality. The
norm of the same continuous L1 gradient curve supplies domination. -/
theorem density_phi_temporal_integral_limit {n : ℕ}
    {g : ℝ → Lp (Point n) 1 (volume : Measure (Point n))} {A B N : ℝ → ℝ} {a b : ℝ}
    (hg : ContinuousOn g (Set.Icc a b)) (hA : ContinuousOn A (Set.Icc a b))
    (hB : ContinuousOn B (Set.Icc a b)) (hN : ContinuousOn N (Set.Icc a b))
    (hA0 : ∀ s ∈ Set.Icc a b, 0 ≤ A s) (hB0 : ∀ s ∈ Set.Icc a b, 0 ≤ B s)
    (hN0 : ∀ s ∈ Set.Icc a b, 0 ≤ N s)
    {δ : ℕ → ℝ} (hδ : ∀ i, 0 < δ i) (hlim : Tendsto δ atTop (nhds 0)) :
    Tendsto (fun i => ∫ s in Set.Icc a b, A s*densityPhiIntegral (δ i) (g s)+B s*N s) atTop
      (nhds (∫ s in Set.Icc a b, A s*‖g s‖+B s*N s)) := by
  have hbound : IntegrableOn (fun s => A s*‖g s‖+B s*N s) (Set.Icc a b) (volume : Measure ℝ) :=
    ((hA.mul hg.norm).add (hB.mul hN)).integrableOn_Icc
  apply tendsto_integral_of_dominated_convergence (fun s => A s*‖g s‖+B s*N s)
  · intro i
    exact ((hA.mul ((densityPhiIntegral_continuous (hδ i)).comp_continuousOn hg)).add
      (hB.mul hN)).aestronglyMeasurable measurableSet_Icc
  · exact hbound
  · intro i
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    obtain ⟨h0, hn⟩ := densityPhiIntegral_le_norm (hδ i).le (g s)
    rw [Real.norm_eq_abs, abs_of_nonneg (add_nonneg (mul_nonneg (hA0 s hs) h0)
      (mul_nonneg (hB0 s hs) (hN0 s hs)))]
    exact add_le_add (mul_le_mul_of_nonneg_left hn (hA0 s hs)) le_rfl
  · exact Eventually.of_forall (fun s =>
      ((densityPhiIntegral_tendsto_norm (g s) (fun i => (hδ i).le) hlim).const_mul (A s)).add_const (B s*N s))

/-- Once the cutoff-free Phi inequalities have been obtained from the PDE,
letting delta tend to zero yields the actual integrated W11 gradient bound. -/
theorem density_W11_bound_of_phi {n : ℕ}
    {g : ℝ → Lp (Point n) 1 (volume : Measure (Point n))} {A B N : ℝ → ℝ} {a b : ℝ}
    (hg : ContinuousOn g (Set.Icc a b)) (hA : ContinuousOn A (Set.Icc a b))
    (hB : ContinuousOn B (Set.Icc a b)) (hN : ContinuousOn N (Set.Icc a b))
    (hA0 : ∀ s ∈ Set.Icc a b, 0 ≤ A s) (hB0 : ∀ s ∈ Set.Icc a b, 0 ≤ B s)
    (hN0 : ∀ s ∈ Set.Icc a b, 0 ≤ N s)
    (hphi : ∀ δ : ℝ, 0 < δ → densityPhiIntegral δ (g b) ≤ densityPhiIntegral δ (g a) +
      ∫ s in Set.Icc a b, A s*densityPhiIntegral δ (g s)+B s*N s) :
    ‖g b‖ ≤ ‖g a‖ + ∫ s in Set.Icc a b, A s*‖g s‖+B s*N s := by
  let δ : ℕ → ℝ := fun i => (1/2 : ℝ)^i
  have hδ (i : ℕ) : 0 < δ i := pow_pos (by norm_num) i
  have hlim : Tendsto δ atTop (nhds 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hI := density_phi_temporal_integral_limit hg hA hB hN hA0 hB0 hN0 hδ hlim
  have ha := densityPhiIntegral_tendsto_norm (g a) (fun i => (hδ i).le) hlim
  have hb := densityPhiIntegral_tendsto_norm (g b) (fun i => (hδ i).le) hlim
  exact le_of_tendsto_of_tendsto hb (ha.add hI) (Eventually.of_forall (fun i => hphi (δ i) (hδ i)))

end
end EAS.HomogeneousEmbedding

#print axioms EAS.HomogeneousEmbedding.density_phi_temporal_integral_limit
#print axioms EAS.HomogeneousEmbedding.density_W11_bound_of_phi
