import EASD.DensityEnergyIntegrated

open MeasureTheory SobolevSpace SobolevSpace.GraphSpace EAS.MixedSobolev EAS.DataApproximation
open EAS.HomogeneousInterpolation
open scoped ENNReal Sobolev

namespace EAS.HomogeneousEmbedding
noncomputable section

/-- Component projection is continuous on the original homogeneous graph. -/
theorem mapHomogeneous_continuous {n k : ℕ} {F G : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] (L : F →L[ℝ] G) :
    Continuous (mapHomogeneous (n := n) (k := k) L) := by
  apply Continuous.subtype_mk
  exact ((L.compLpL ∞ volume).continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
    (continuous_pi (fun a => (L.compLpL 2 volume).continuous.comp
      ((continuous_apply a).comp (continuous_snd.comp continuous_subtype_val))))

/-- Quadratic top-word energy is continuous in the Banach graph topology. -/
theorem topWordEnergy_continuous {n m : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] :
    Continuous (topWordEnergy : VelocitySpace n m F → ℝ) := by
  apply Real.continuous_sqrt.comp
  apply continuous_finsetSum
  intro a _
  exact ((continuous_apply a).comp (continuous_snd.comp continuous_subtype_val)).norm.pow 2

/-- Continuity of the physical Jacobian coefficient. -/
theorem weakJacobianSize_continuous {n m : ℕ} [NeZero n] (hm : (n : ℝ) < 2 * m) :
    Continuous (weakJacobianSize hm : VelocitySpace n (m+1) (Point n) → ℝ) := by
  apply continuous_finsetSum
  intro i _
  apply continuous_finsetSum
  intro j _
  exact ((homogeneousGradientBaseCLM hm i).continuous.comp
    (mapHomogeneous_continuous (EuclideanSpace.proj j))).norm

/-- Continuity of the physical density gradient coefficient. -/
theorem densityGradientSize_continuous {n k : ℕ} [NeZero n] (hk : (n : ℝ) < 2 * k) :
    Continuous (densityGradientSize hk : W^{k+1,2}(ℝ^n) → ℝ) := by
  unfold densityGradientSize
  simp only [densityGradientClass_eq_operator]
  apply continuous_finsetSum
  intro i _
  exact ((sobolevBoundedBaseCLM hk).continuous.comp (partialDerivCLM i).continuous).norm

/-- Time integrability of the manuscript's density rate follows from the
continuity of the actual density and velocity curves. -/
theorem densityNormRate_continuousOn {n k : ℕ} [NeZero n] (hk : (n : ℝ) < 2 * k)
    {U : ℝ → VelocitySpace n (k+2) (Point n)} {S : ℝ → W^{k+1,2}(ℝ^n)} {I : Set ℝ}
    (hU : ContinuousOn U I) (hS : ContinuousOn S I) :
    ContinuousOn (fun s => densityNormRate hk (U s) (S s)) I := by
  unfold densityNormRate
  simp only [densityBoundedClass_eq_operator]
  exact ((weakJacobianSize_continuous _).comp_continuousOn hU).mul
    (Real.continuous_sqrt.comp_continuousOn (densityJetEnergy_continuous.comp_continuousOn hS)) |>.add
      (((densityGradientSize_continuous hk).comp_continuousOn hS).add
        (((sobolevBoundedBaseCLM _).continuous.comp_continuousOn hS).norm) |>.mul
          (topWordEnergy_continuous.comp_continuousOn hU))

/-- Time integrability of the physical rate is automatic for continuous
velocity and density curves, eliminating the extra analytic hypothesis. -/
theorem physical_density_norm_integrated_continuous {n k : ℕ} [NeZero n] (hk : (n : ℝ) < 2 * k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (U : ℝ → VelocitySpace n (k+2) (Point n))
      (R V : ℝ → W^{(k+1)+2,2}(ℝ^n)) (Q : ℝ → W^{k+1,2}(ℝ^n)) (a b ε : ℝ),
      a ≤ b → 0 ≤ ε → ContinuousOn U (Set.Icc a b) → ContinuousOn R (Set.Icc a b) →
      (∀ t ∈ Set.Ioo a b, HasDerivAt R (V t) t) →
      (∀ t ∈ Set.Ioo a b, DensityDivergenceProduct
        (by push_cast; linarith : (n : ℝ) < 2 * (k+1 : ℕ)) (U t)
        (lowerOrderCLM (by omega : k+1 ≤ (k+1)+2) (R t)) (Q t)) →
      (∀ t ∈ Set.Ioo a b, RegularizedDensityPDE
        (densityVelocityCoefficients (by push_cast; linarith) (U t)) (R t) (V t) (Q t) ε) →
      Real.sqrt (densityJetEnergy (lowerOrderCLM (by omega : k+1 ≤ (k+1)+2) (R b))) ≤
        Real.sqrt (densityJetEnergy (lowerOrderCLM (by omega : k+1 ≤ (k+1)+2) (R a))) +
        ∫ s in a..b, C * densityNormRate hk (U s) (lowerOrderCLM (by omega : k+1 ≤ (k+1)+2) (R s)) := by
  obtain ⟨C, hC, hb⟩ := physical_density_norm_integrated (n := n) hk
  refine ⟨C, hC, fun U R V Q a b ε hab hε hU hR hdot hQ hpde => ?_⟩
  apply hb U R V Q a b ε hab hε hR hdot hQ hpde
  have hS := (lowerOrderCLM (by omega : k+1 ≤ (k+1)+2)).continuous.comp_continuousOn hR
  exact (continuousOn_const.mul (densityNormRate_continuousOn hk hU hS)).integrableOn_Icc

end
end EAS.HomogeneousEmbedding

#print axioms EAS.HomogeneousEmbedding.mapHomogeneous_continuous
#print axioms EAS.HomogeneousEmbedding.topWordEnergy_continuous
#print axioms EAS.HomogeneousEmbedding.weakJacobianSize_continuous
#print axioms EAS.HomogeneousEmbedding.densityGradientSize_continuous
#print axioms EAS.HomogeneousEmbedding.densityNormRate_continuousOn

#print axioms EAS.HomogeneousEmbedding.physical_density_norm_integrated_continuous
