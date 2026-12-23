import EASD.PhysicalDensityEnergy

open MeasureTheory SobolevSpace SobolevSpace.GraphSpace EAS.MixedSobolev EAS.DataApproximation
open EAS.HomogeneousInterpolation
open scoped ENNReal Sobolev

namespace EAS.HomogeneousEmbedding
noncomputable section

/-- The finite ordered-word energy is continuous on the actual Hm graph. -/
theorem densityJetEnergy_continuous {n m : ℕ} :
    Continuous (densityJetEnergy : W^{m,2}(ℝ^n) → ℝ) := by
  apply continuous_finsetSum
  intro a _
  exact (sobolevWordVolumeCLM (jetWord a)).continuous.norm.pow 2

/-- Gronwall with the PHYSICAL velocity coefficient. Source bounds and the
commutator identity have been discharged internally. The result is uniform
in nonnegative viscosity, conditional on a regularized solution of the PDE. -/
theorem physical_density_gronwall {n k : ℕ} [NeZero n] (hk : (n : ℝ) < 2 * k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (U : ℝ → VelocitySpace n (k+2) (Point n))
      (R V : ℝ → W^{(k+1)+2,2}(ℝ^n)) (Q : ℝ → W^{k+1,2}(ℝ^n)) (t₀ T ε M : ℝ),
      0 ≤ ε → ContinuousOn R (Set.Icc t₀ T) →
      (∀ t ∈ Set.Ico t₀ T, HasDerivAt R (V t) t) →
      (∀ t ∈ Set.Ico t₀ T, DensityDivergenceProduct
        (by push_cast; linarith : (n : ℝ) < 2 * (k+1 : ℕ)) (U t)
        (lowerOrderCLM (by omega : k+1 ≤ (k+1)+2) (R t)) (Q t)) →
      (∀ t ∈ Set.Ico t₀ T, RegularizedDensityPDE
        (densityVelocityCoefficients (by push_cast; linarith) (U t)) (R t) (V t) (Q t) ε) →
      (∀ t ∈ Set.Ico t₀ T, weakJacobianSize
        (by push_cast; linarith : (n : ℝ) < 2 * (k+1 : ℕ)) (U t) + topWordEnergy (U t) ≤ M) →
      ∀ t ∈ Set.Icc t₀ T,
        densityJetEnergy (lowerOrderCLM (by omega : k+1 ≤ (k+1)+2) (R t)) ≤
          densityJetEnergy (lowerOrderCLM (by omega : k+1 ≤ (k+1)+2) (R t₀)) * Real.exp (C*M*(t-t₀)) := by
  obtain ⟨C, hC, hb⟩ := physical_density_energy_deriv_le (n := n) hk
  refine ⟨C, hC, fun U R V Q t₀ T ε M hε hcont hR hQ hpde hM => ?_⟩
  let L : W^{(k+1)+2,2}(ℝ^n) →L[ℝ] W^{k+1,2}(ℝ^n) := lowerOrderCLM (by omega)
  let S : ℝ → W^{k+1,2}(ℝ^n) := fun s => L (R s)
  let E : ℝ → ℝ := fun s => densityJetEnergy (S s)
  have hc : ContinuousOn E (Set.Icc t₀ T) :=
    densityJetEnergy_continuous.comp_continuousOn (L.continuous.comp_continuousOn hcont)
  have hd (t : ℝ) (ht : t ∈ Set.Ico t₀ T) : DifferentiableAt ℝ E t :=
    (densityJetEnergy_hasDerivAt S (L (V t)) t
      (L.hasFDerivAt.comp_hasDerivAt t (hR t ht))).differentiableAt
  have hgr : ∀ t ∈ Set.Icc t₀ T, E t ≤ gronwallBound (E t₀) (C*M) 0 (t-t₀) := by
    apply le_gronwallBound_of_liminf_deriv_right_le (f' := deriv E) hc
    · intro t ht r hr
      exact (hd t ht).hasDerivAt.hasDerivWithinAt.liminf_right_slope_le hr
    · exact le_rfl
    · intro t ht
      have he := hb (U t) R (V t) (Q t) t ε hε (hR t ht) (hQ t ht) (hpde t ht)
      have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hM t ht) hC)
        (densityJetEnergy_nonneg (S t))
      simpa only [add_zero] using he.trans hm
  simpa only [gronwallBound_ε0] using hgr

/-- The same energy bound gives the canonical Hm norm bound, with only the
explicit finite multiplicity from ordered words in the initial constant. -/
theorem density_Hm_sq_bound_of_energy {n m : ℕ} (S S₀ : W^{m,2}(ℝ^n)) (a : ℝ)
    (h : densityJetEnergy S ≤ densityJetEnergy S₀ * Real.exp a) :
    ‖S‖ ^ 2 ≤ (Fintype.card (JetIndex n m) : ℝ) * ‖S₀‖ ^ 2 * Real.exp a := by
  exact (norm_sq_le_densityJetEnergy S).trans (h.trans
    (mul_le_mul_of_nonneg_right (densityJetEnergy_le_card_mul_norm_sq S₀) (Real.exp_pos a).le))

end
end EAS.HomogeneousEmbedding

#print axioms EAS.HomogeneousEmbedding.densityJetEnergy_continuous
#print axioms EAS.HomogeneousEmbedding.physical_density_gronwall
#print axioms EAS.HomogeneousEmbedding.density_Hm_sq_bound_of_energy
