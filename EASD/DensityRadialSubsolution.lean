import EASD.DensityCutoffLimit

open MeasureTheory EAS.MixedSobolev PDE SobolevSpace.Approximation
open scoped InnerProductSpace Gradient Topology

namespace EAS.HomogeneousEmbedding
noncomputable section
set_option maxHeartbeats 800000

/-- The cutoff-free integrated subsolution estimate is deduced from the
pointwise PDE using radial cutoffs; the spatial errors disappear in time. -/
theorem density_subsolution_integrated {n : ℕ}
    {f D H r : ℝ → Point n → ℝ} {U : ℝ → Point n → Point n}
    {I : Set ℝ} {A B M : ℝ → ℝ} {s₀ T ε : ℝ}
    (hI : IsOpen I) (hinterval : Set.Icc s₀ T ⊆ I) (horder : s₀ ≤ T) (hε : 0 ≤ ε)
    (hfc : ContinuousOn f.uncurry (I ×ˢ Set.univ)) (hDc : ContinuousOn D.uncurry (I ×ˢ Set.univ))
    (htime : ∀ s ∈ I, ∀ x, HasDerivAt (fun t => f t x) (D s x) s)
    (hfspace : ∀ s ∈ I, ContDiff ℝ 2 (f s)) (hUspace : ∀ s ∈ I, ContDiff ℝ 1 (U s))
    (hHspace : ∀ s ∈ I, Continuous (H s))
    (hfL1 : ∀ s ∈ I, Integrable (f s)) (hrL1 : ∀ s ∈ I, Integrable (r s))
    (hf0 : ∀ s ∈ I, ∀ x, 0 ≤ f s x) (hB0 : ∀ s ∈ I, 0 ≤ B s)
    (hA0 : ∀ s ∈ I, 0 ≤ A s) (hM0 : ∀ s ∈ I, 0 ≤ M s)
    (hsource : ∀ s ∈ I, ∀ x, H s x ≤ B s*|r s x|)
    (hvel : ∀ s ∈ I, ∀ x, ‖U s x‖ ≤ M s)
    (hpde : ∀ s ∈ I, ∀ x, D s x+(fderiv ℝ (f s) x (U s x)+PDE.divergence (U s) x*f s x)-
      ε*Laplacian.laplacian (f s) x ≤ A s*f s x+H s x)
    (hA : ContinuousOn A (Set.Icc s₀ T)) (hB : ContinuousOn B (Set.Icc s₀ T))
    (hM : ContinuousOn M (Set.Icc s₀ T))
    (hX : ContinuousOn (fun s => ∫ x, f s x) (Set.Icc s₀ T))
    (hN : ContinuousOn (fun s => ∫ x, |r s x|) (Set.Icc s₀ T)) :
    (∫ x, f T x) ≤ (∫ x, f s₀ x) +
      ∫ s in Set.Icc s₀ T, A s*(∫ x, f s x)+B s*(∫ x, |r s x|) := by
  obtain ⟨Ka, hKa, hgrad⟩ := PDE.Analysis.exists_norm_fderiv_radialCutoff_le n
  obtain ⟨Kb, hKb, hlap⟩ := exists_abs_laplacian_radialCutoff_le (n := n)
  let η : ℕ → ℝ := fun k => ((k : ℝ)+1)⁻¹
  let E : ℕ → ℝ → ℝ := fun k s => ∫ x, radialCutoff ((k : ℝ)+1) x*f s x
  have hpos (k : ℕ) : (0 : ℝ) < (k : ℝ)+1 := by positivity
  have hη0 (k : ℕ) : 0 ≤ η k := by dsimp [η]; positivity
  have hη1 (k : ℕ) : η k ≤ 1 := by
    exact inv_le_one_of_one_le₀ (show (1 : ℝ) ≤ (k : ℝ)+1 by nlinarith only [Nat.cast_nonneg (α := ℝ) k])
  have hη : Filter.Tendsto η Filter.atTop (nhds 0) := by
    simpa only [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hcutSmooth (k : ℕ) : ContDiff ℝ 2 (radialCutoff (n := n) ((k : ℝ)+1)) :=
    (radialCutoff_contDiff _).of_le (by simp)
  have hElimit (s : ℝ) (hs : s ∈ Set.Icc s₀ T) :
      Filter.Tendsto (fun k => E k s) Filter.atTop (nhds (∫ x, f s x)) :=
    PDE.Analysis.tendsto_integral_radialCutoff_mul (hfL1 s (hinterval hs))
  have hEcont (k : ℕ) : ContinuousOn (E k) (Set.Icc s₀ T) := by
    intro s hs
    exact (density_cutoff_hasDerivAt_integral hI (hcutSmooth k).continuous
      (radialCutoff_hasCompactSupport (hpos k)) hfc hDc htime (hinterval hs)).continuousAt.continuousWithinAt
  have hEb (k : ℕ) (s : ℝ) (hs : s ∈ Set.Icc s₀ T) : 0 ≤ E k s ∧ E k s ≤ ∫ x, f s x := by
    constructor
    · exact integral_nonneg (fun x => mul_nonneg (radialCutoff_mem_Icc _ x).1 (hf0 s (hinterval hs) x))
    · apply integral_mono
        (density_cutoff_mul_integrable (hcutSmooth k).continuous (hfspace s (hinterval hs)).continuous
          (radialCutoff_hasCompactSupport (hpos k))) (hfL1 s (hinterval hs))
      intro x
      exact mul_le_of_le_one_left (hf0 s (hinterval hs) x) (radialCutoff_mem_Icc _ x).2
  apply density_cutoff_time_limit (a := fun k => Ka*η k) (b := fun k => Kb*(η k)^2)
    (Ka := Ka) (Kb := Kb) horder hX hA hB hN hM hEcont
    (fun s hs => hA0 s (hinterval hs)) (fun s hs => hB0 s (hinterval hs))
    (fun s _ => integral_nonneg (fun x => abs_nonneg _)) (fun s hs => hM0 s (hinterval hs))
    (fun s hs => integral_nonneg (hf0 s (hinterval hs))) hε hEb
  · intro k
    exact ⟨mul_nonneg hKa (hη0 k), mul_le_of_le_one_right hKa (hη1 k)⟩
  · intro k
    exact ⟨mul_nonneg hKb (sq_nonneg _), mul_le_of_le_one_right hKb (by nlinarith only [hη0 k, hη1 k])⟩
  · simpa only [mul_zero] using hη.const_mul Ka
  · simpa only [zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero] using (hη.pow 2).const_mul Kb
  · exact hElimit
  · intro k
    have hl (x : Point n) : |Laplacian.laplacian (radialCutoff ((k : ℝ)+1)) x| ≤ Kb*(η k)^2 := by
      rw [← (hcutSmooth k).contDiffAt.coordinate_laplacian_eq_laplacian]
      exact hlap _ (hpos k) x
    exact density_cutoff_time_bound hI hinterval horder hε (hcutSmooth k)
      (radialCutoff_hasCompactSupport (hpos k)) (radialCutoff_mem_Icc _)
      (mul_nonneg hKa (hη0 k)) (hgrad _ (hpos k)) hl
      hfc hDc htime hfspace hUspace hHspace hfL1 hrL1 hf0 hB0 hsource hvel hpde hA hB hM hX hN

end
end EAS.HomogeneousEmbedding

#print axioms EAS.HomogeneousEmbedding.density_subsolution_integrated
