import EASD.LowDensityWeakTesting
import EASD.HomogeneousUniformBridge

open MeasureTheory FourierTransform SobolevSpace SobolevSpace.GraphSpace EAS.MixedSobolev
open EAS.HomogeneousInterpolation
open scoped ENNReal Sobolev SchwartzMap

namespace EAS.HomogeneousEmbedding
noncomputable section

/-- The physical low cutoff supplies the positive graph-coordinate bounds
needed for the low density commutator, uniformly over all derivative orders. -/
theorem realLowCutoff_graph_positive_bound {n m : ℕ} (χ : 𝓢(Point n, ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : Lp ℂ ∞ (volume : Measure (Point n)))
      (g : Fin n → Lp ℂ ∞ (volume : Measure (Point n))),
      (∀ i, VectorValued.HasWeakDerivativeOn ⊤ [i] u (g i)) →
      ∀ (L : W^{m,∞}(ℝ^n)), baseRepresentative L =ᵐ[volume] realLowCutoff χ u →
      ∀ β : List (Fin n), 0 < β.length → β.length ≤ m →
        ‖wordCoordinateCLM m β L‖ ≤ C * ∑ i : Fin n, ‖g i‖ := by
  obtain ⟨C, hC, hb⟩ := realLowCutoff_positive_words_le_order (n := n) χ m
  refine ⟨C, hC, fun u g hg L hL β hβ hm => ?_⟩
  have he := wordCoordinate_smooth_ae L _ (realLowCutoff_smooth χ u) hL β hm
  have hn : 0 ≤ C * ∑ i : Fin n, ‖g i‖ := mul_nonneg hC
    (Finset.sum_nonneg (fun _ _ => norm_nonneg _))
  have hbound : ∀ᵐ x ∂domainMeasure n Set.univ,
      ‖wordCoordinateCLM m β L x‖ ≤ C * ∑ i : Fin n, ‖g i‖ := by
    simp only [domainMeasure, Measure.restrict_univ]
    filter_upwards [he] with x hx
    rw [hx]
    exact hb u g hg β hβ hm x
  rw [Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable _)]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (eLpNormEssSup_le_of_ae_bound hbound)).trans_eq (ENNReal.toReal_ofReal hn)

/-- The manuscript's low-frequency density commutator bound for the original
homogeneous velocity and arbitrary weak Hm density, at every order <= m. -/
theorem low_density_cutoff_estimate {n m k : ℕ} [NeZero n]
    (hk : (n : ℝ) < 2 * k) (χ : 𝓢(Point n, ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (U : VelocitySpace n (k + 1) ℝ)
      (L : W^{m,∞}(ℝ^n)),
      baseRepresentative L =ᵐ[volume] realLowCutoff χ (Complex.ofRealCLM.compLp U.val.1) →
      ∀ (R : W^{m,2}(ℝ^n)) (α : List (Fin n)), α.length ≤ m → ∀ j : Fin n,
        ‖lowDensityCommutator L R α j‖ ≤ C *
          (∑ i : Fin n, ‖homogeneousGradientBaseCLM hk i U‖) * ‖R‖ := by
  obtain ⟨K, hK, hb⟩ := realLowCutoff_graph_positive_bound (n := n) (m := m) χ
  refine ⟨(2 : ℝ) ^ m * K, mul_nonneg (by positivity) hK, fun U L hL R α hα j => ?_⟩
  let g (i : Fin n) := homogeneousGradientBaseCLM hk i U
  let gc (i : Fin n) := Complex.ofRealCLM.compLp (g i)
  have hg (i : Fin n) : VectorValued.HasWeakDerivativeOn ⊤ [i]
      (Complex.ofRealCLM.compLp U.val.1) (gc i) :=
    mapped_weak_derivative Complex.ofRealCLM U.val.1 (g i) [i]
      (VectorValued.hasWeakDerivativeOn_real_iff.mpr (homogeneousGradientBaseCLM_weak hk i U))
  have hgc : (∑ i : Fin n, ‖gc i‖) ≤ ∑ i : Fin n, ‖g i‖ :=
    Finset.sum_le_sum (fun i _ => by simpa [gc] using Complex.ofRealCLM.norm_compLp_le (g i))
  have hpos : 0 ≤ K * ∑ i : Fin n, ‖g i‖ := mul_nonneg hK
    (Finset.sum_nonneg (fun _ _ => norm_nonneg _))
  have hcoeff (β : List (Fin n)) (hp : 0 < β.length) (hm : β.length ≤ m) :
      ‖wordCoordinateCLM m β L‖ ≤ K * ∑ i : Fin n, ‖g i‖ :=
    (hb _ gc hg L hL β hp hm).trans (mul_le_mul_of_nonneg_left hgc hK)
  calc
    _ ≤ (2 : ℝ) ^ m * (K * ∑ i : Fin n, ‖g i‖) * ‖R‖ :=
      lowDensityCommutator_bound L R _ hpos hcoeff α hα j
    _ = _ := by ring

end
end EAS.HomogeneousEmbedding

#print axioms EAS.HomogeneousEmbedding.realLowCutoff_graph_positive_bound
#print axioms EAS.HomogeneousEmbedding.low_density_cutoff_estimate
