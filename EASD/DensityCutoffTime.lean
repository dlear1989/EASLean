import EASD.DensityCutoffError

open MeasureTheory EAS.MixedSobolev PDE
open scoped InnerProductSpace Gradient Topology

namespace EAS.HomogeneousEmbedding
noncomputable section
set_option maxHeartbeats 800000

/-- Space-time integration of the actual pointwise subsolution against a
compact cutoff, with the cutoff errors explicitly estimated in L1. -/
theorem density_cutoff_time_bound {n : ℕ}
    {f D H r : ℝ → Point n → ℝ} {U : ℝ → Point n → Point n}
    {I : Set ℝ} {ζ : Point n → ℝ} {A B M : ℝ → ℝ} {s₀ T ε a b : ℝ}
    (hI : IsOpen I) (hinterval : Set.Icc s₀ T ⊆ I) (horder : s₀ ≤ T) (hε : 0 ≤ ε)
    (hζ : ContDiff ℝ 2 ζ) (hc : HasCompactSupport ζ) (hζ01 : ∀ x, ζ x ∈ Set.Icc (0:ℝ) 1)
    (ha : 0 ≤ a) (hgrad : ∀ x, ‖fderiv ℝ ζ x‖ ≤ a) (hlap : ∀ x, |Laplacian.laplacian ζ x| ≤ b)
    (hfc : ContinuousOn f.uncurry (I ×ˢ Set.univ)) (hDc : ContinuousOn D.uncurry (I ×ˢ Set.univ))
    (htime : ∀ s ∈ I, ∀ x, HasDerivAt (fun t => f t x) (D s x) s)
    (hfspace : ∀ s ∈ I, ContDiff ℝ 2 (f s)) (hUspace : ∀ s ∈ I, ContDiff ℝ 1 (U s))
    (hHspace : ∀ s ∈ I, Continuous (H s))
    (hfL1 : ∀ s ∈ I, Integrable (f s)) (hrL1 : ∀ s ∈ I, Integrable (r s))
    (hf0 : ∀ s ∈ I, ∀ x, 0 ≤ f s x) (hB0 : ∀ s ∈ I, 0 ≤ B s)
    (hsource : ∀ s ∈ I, ∀ x, H s x ≤ B s*|r s x|)
    (hvel : ∀ s ∈ I, ∀ x, ‖U s x‖ ≤ M s)
    (hpde : ∀ s ∈ I, ∀ x, D s x+(fderiv ℝ (f s) x (U s x)+PDE.divergence (U s) x*f s x)-
      ε*Laplacian.laplacian (f s) x ≤ A s*f s x+H s x)
    (hA : ContinuousOn A (Set.Icc s₀ T)) (hB : ContinuousOn B (Set.Icc s₀ T))
    (hM : ContinuousOn M (Set.Icc s₀ T))
    (hX : ContinuousOn (fun s => ∫ x, f s x) (Set.Icc s₀ T))
    (hN : ContinuousOn (fun s => ∫ x, |r s x|) (Set.Icc s₀ T)) :
    (∫ x, ζ x*f T x) ≤ (∫ x, ζ x*f s₀ x) +
      ∫ s in Set.Icc s₀ T, A s*(∫ x, ζ x*f s x) + B s*(∫ x, |r s x|) +
        (a*M s+ε*b)*(∫ x, f s x) := by
  let E : ℝ → ℝ := fun s => ∫ x, ζ x*f s x
  let rate : ℝ → ℝ := fun s => A s*E s+B s*(∫ x, |r s x|)+(a*M s+ε*b)*(∫ x, f s x)
  have hDspace (s : ℝ) (hs : s ∈ I) : Continuous (D s) :=
    continuousOn_univ.mp (hDc.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun x _ => ⟨hs, Set.mem_univ x⟩))
  have hE (s : ℝ) (hs : s ∈ I) : HasDerivAt E (∫ x, ζ x*D s x) s :=
    density_cutoff_hasDerivAt_integral hI hζ.continuous hc hfc hDc htime hs
  have hEc : ContinuousOn E (Set.Icc s₀ T) := fun s hs => (hE s (hinterval hs)).continuousAt.continuousWithinAt
  have hrate : ContinuousOn rate (Set.Icc s₀ T) :=
    ((hA.mul hEc).add (hB.mul hN)).add
      (((continuousOn_const.mul hM).add continuousOn_const).mul hX)
  have hbound (s : ℝ) (hs : s ∈ I) : deriv E s ≤ rate s := by
    rw [(hE s hs).deriv]
    have hp := density_cutoff_subsolution_integral (A s) ε hζ (hfspace s hs) (hUspace s hs)
      (hDspace s hs) (hHspace s hs) hc (fun x => (hζ01 x).1) (hpde s hs)
    have he := density_cutoff_error_bound hζ (hUspace s hs).continuous (hfL1 s hs) (hf0 s hs)
      a b (M s) ε ha hε hgrad hlap (hvel s hs)
    have hiH := density_cutoff_mul_integrable hζ.continuous (hHspace s hs) hc
    have hiN : Integrable (fun x => B s*|r s x|) := by
      simpa only [Real.norm_eq_abs] using (hrL1 s hs).norm.const_mul (B s)
    have hsrc : (∫ x, ζ x*H s x) ≤ B s*(∫ x, |r s x|) := by
      rw [← integral_const_mul]
      apply integral_mono hiH hiN
      intro x
      calc
        _ ≤ ζ x*(B s*|r s x|) := mul_le_mul_of_nonneg_left (hsource s hs x) (hζ01 x).1
        _ ≤ _ := mul_le_of_le_one_left (mul_nonneg (hB0 s hs) (abs_nonneg _)) (hζ01 x).2
    dsimp only [rate, E]
    linarith only [hp, he, hsrc]
  have hFTC : E T-E s₀ ≤ ∫ s in s₀..T, rate s := by
    apply intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le horder hEc
    · intro s hs
      exact (hE s (hinterval ⟨hs.1.le, hs.2.le⟩)).differentiableAt.hasDerivAt.hasDerivWithinAt
    · exact hrate.integrableOn_Icc
    · intro s hs
      exact hbound s (hinterval ⟨hs.1.le, hs.2.le⟩)
  have hh : E T-E s₀ ≤ ∫ s in Set.Icc s₀ T, rate s := by
    simpa only [intervalIntegral.integral_of_le horder, integral_Icc_eq_integral_Ioc] using hFTC
  change E T ≤ E s₀ + ∫ s in Set.Icc s₀ T, rate s
  linarith only [hh]

end
end EAS.HomogeneousEmbedding

#print axioms EAS.HomogeneousEmbedding.density_cutoff_time_bound
