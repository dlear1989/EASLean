import EASD.DensityEnergySquareRoot
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open MeasureTheory SobolevSpace SobolevSpace.GraphSpace EAS.MixedSobolev EAS.DataApproximation
open EAS.HomogeneousInterpolation
open scoped ENNReal Sobolev

namespace EAS.HomogeneousEmbedding
noncomputable section

/-- Integrating the positive-delta estimate and passing delta to zero yields
the norm inequality. This remains valid through zeros of the energy. -/
theorem energy_sqrt_integrated {E F : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn E (Set.Icc a b)) (hn : ∀ t ∈ Set.Icc a b, 0 ≤ E t)
    (hd : ∀ t ∈ Set.Ioo a b, DifferentiableAt ℝ E t)
    (hF : IntegrableOn F (Set.Icc a b))
    (hbound : ∀ δ : ℝ, 0 < δ → ∀ t ∈ Set.Ioo a b,
      deriv (fun s => Real.sqrt (E s + δ^2)) t ≤ F t) :
    Real.sqrt (E b) ≤ Real.sqrt (E a) + ∫ s in a..b, F s := by
  have hδ (δ : ℝ) (hp : 0 < δ) :
      Real.sqrt (E b + δ^2) - Real.sqrt (E a + δ^2) ≤ ∫ s in a..b, F s := by
    apply intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hab
      ((Real.continuous_sqrt.comp_continuousOn (hc.add continuousOn_const)))
    · intro t ht
      have he : 0 < E t + δ^2 := by nlinarith only [hn t ⟨ht.1.le, ht.2.le⟩, sq_pos_of_pos hp]
      exact (((hd t ht).hasDerivAt.add_const (δ^2)).sqrt (ne_of_gt he)).differentiableAt.hasDerivAt.hasDerivWithinAt
    · exact hF
    · exact hbound δ hp
  have hlim : Continuous (fun δ : ℝ => Real.sqrt (E b+δ^2) - Real.sqrt (E a+δ^2)) := by fun_prop
  have hh := ContinuousWithinAt.closure_le
    (show (0 : ℝ) ∈ closure (Set.Ioi (0 : ℝ)) by simp)
    hlim.continuousWithinAt continuousWithinAt_const hδ
  simp only [zero_pow (by norm_num : (2 : ℕ) ≠ 0), add_zero] at hh
  linarith only [hh]

/-- The physical right side of the manuscript's density norm estimate,
using the equivalent ordered-word norm sqrt(E). -/
def densityNormRate {n k : ℕ} [NeZero n] (hk : (n : ℝ) < 2 * k)
    (U : VelocitySpace n (k+2) (Point n)) (S : W^{k+1,2}(ℝ^n)) : ℝ :=
  weakJacobianSize (by push_cast; linarith : (n : ℝ) < 2 * (k+1 : ℕ)) U * Real.sqrt (densityJetEnergy S) +
    (densityGradientSize hk S + ‖densityBoundedClass (by push_cast; linarith : (n : ℝ) < 2 * (k+1 : ℕ)) S‖) * topWordEnergy U

/-- The manuscript's integrated density Hm norm estimate follows from the
order-zero PDE; neither a differentiated PDE nor a norm differential inequality
is assumed. The time integrability of its physical right side is explicit. -/
theorem physical_density_norm_integrated {n k : ℕ} [NeZero n] (hk : (n : ℝ) < 2 * k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (U : ℝ → VelocitySpace n (k+2) (Point n))
      (R V : ℝ → W^{(k+1)+2,2}(ℝ^n)) (Q : ℝ → W^{k+1,2}(ℝ^n)) (a b ε : ℝ),
      a ≤ b → 0 ≤ ε → ContinuousOn R (Set.Icc a b) →
      (∀ t ∈ Set.Ioo a b, HasDerivAt R (V t) t) →
      (∀ t ∈ Set.Ioo a b, DensityDivergenceProduct
        (by push_cast; linarith : (n : ℝ) < 2 * (k+1 : ℕ)) (U t)
        (lowerOrderCLM (by omega : k+1 ≤ (k+1)+2) (R t)) (Q t)) →
      (∀ t ∈ Set.Ioo a b, RegularizedDensityPDE
        (densityVelocityCoefficients (by push_cast; linarith) (U t)) (R t) (V t) (Q t) ε) →
      IntegrableOn (fun s => C * densityNormRate hk (U s)
        (lowerOrderCLM (by omega : k+1 ≤ (k+1)+2) (R s))) (Set.Icc a b) →
      Real.sqrt (densityJetEnergy (lowerOrderCLM (by omega : k+1 ≤ (k+1)+2) (R b))) ≤
        Real.sqrt (densityJetEnergy (lowerOrderCLM (by omega : k+1 ≤ (k+1)+2) (R a))) +
        ∫ s in a..b, C * densityNormRate hk (U s) (lowerOrderCLM (by omega : k+1 ≤ (k+1)+2) (R s)) := by
  obtain ⟨C, hC, hb⟩ := physical_density_sqrt_energy_deriv_le (n := n) hk
  refine ⟨C, hC, fun U R V Q a b ε hab hε hcont hR hQ hpde hF => ?_⟩
  let L : W^{(k+1)+2,2}(ℝ^n) →L[ℝ] W^{k+1,2}(ℝ^n) := lowerOrderCLM (by omega)
  let S : ℝ → W^{k+1,2}(ℝ^n) := fun s => L (R s)
  apply energy_sqrt_integrated hab
    (densityJetEnergy_continuous.comp_continuousOn (L.continuous.comp_continuousOn hcont))
    (fun t _ => densityJetEnergy_nonneg (S t))
  · intro t ht
    exact (densityJetEnergy_hasDerivAt S (L (V t)) t
      (L.hasFDerivAt.comp_hasDerivAt t (hR t ht))).differentiableAt
  · exact hF
  · intro δ hδ t ht
    exact hb (U t) R (V t) (Q t) t ε δ hε hδ (hR t ht) (hQ t ht) (hpde t ht)

end
end EAS.HomogeneousEmbedding

#print axioms EAS.HomogeneousEmbedding.energy_sqrt_integrated
#print axioms EAS.HomogeneousEmbedding.physical_density_norm_integrated
