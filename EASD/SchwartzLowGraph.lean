import EASD.BoundedDerivatives
import PDE.Spaces.Sobolev.GraphSpace.Representatives.Classical
import PDE.FDeriv.PartialDeriv.Norm

open MeasureTheory SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal Sobolev Convolution SchwartzMap

namespace EAS.HomogeneousEmbedding
noncomputable section

/-- A real C^m function with globally bounded derivatives through order m
represents an actual W^{m,infinity} graph, including all weak derivative relations. -/
theorem exists_Wtop_of_bounded_derivatives {n m : ℕ} (f : Point n → ℝ)
    (hf : ContDiff ℝ m f)
    (hb : ∀ j ≤ m, ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ j f x‖ ≤ C) :
    ∃ L : W^{m,∞}(ℝ^n), baseRepresentative L =ᵐ[volume] f := by
  have hmem (a : DerivIndex n m) :
      MemLp (PDE.iteratedPartialDeriv a.toList f) ∞ (domainMeasure n Set.univ) := by
    obtain ⟨C, hC⟩ := hb a.toList.length a.toList_length_le
    apply memLp_top_of_bound
      (PDE.contDiff_iteratedPartialDeriv_of_le hf a.toList a.toList_length_le).continuous.aestronglyMeasurable C
    apply ae_of_all
    intro x
    exact (PDE.norm_iteratedPartialDeriv_le_norm_iteratedFDeriv a.toList
      (hf.contDiffAt.of_le (by exact_mod_cast a.toList_length_le))).trans (hC x)
  obtain ⟨L, hL⟩ := exists_of_contDiffOn_memLp isOpen_univ hf.contDiffOn hmem
  refine ⟨L, ?_⟩
  change (L.val (baseIndex n m) : Point n → ℝ) =ᵐ[volume] f
  have hbase := hL (baseIndex n m)
  simpa only [baseIndex_toList, PDE.iteratedPartialDeriv, domainMeasure, Measure.restrict_univ] using hbase

/-- The real part of a Schwartz convolution of a bounded field belongs to
W^{m,infinity} for EVERY finite m. No L² assumption is made on the field. -/
theorem schwartz_low_Wtop {n m : ℕ} (K : 𝓢(Point n, ℂ))
    (u : Lp ℂ ∞ (volume : Measure (Point n))) :
    ∃ L : W^{m,∞}(ℝ^n), baseRepresentative L =ᵐ[volume]
      fun x => ((K ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] u) x).re := by
  let b : Point n → ℂ := K ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] u
  have hw := PDE.integrable_polynomialWeight_smul_of_memLp le_top (Lp.memLp u)
  have hs : ContDiff ℝ (⊤ : ℕ∞) b :=
    SchwartzMap.contDiff_convolution (ContinuousLinearMap.mul ℝ ℂ) K hw
  have hsreal : ContDiff ℝ m (fun x => (b x).re) :=
    Complex.reCLM.contDiff.comp (hs.of_le (by simp))
  apply exists_Wtop_of_bounded_derivatives (fun x => (b x).re) hsreal
  intro j hj
  obtain ⟨C, _, hC⟩ := schwartz_convolution_derivatives_bounded j (ContinuousLinearMap.mul ℝ ℂ) K u
  refine ⟨‖Complex.reCLM‖ * C, fun x => ?_⟩
  exact (Complex.reCLM.norm_iteratedFDeriv_comp_left hs.contDiffAt (by simp)).trans
    (mul_le_mul_of_nonneg_left (hC x) (norm_nonneg _))

end
end EAS.HomogeneousEmbedding

#print axioms EAS.HomogeneousEmbedding.exists_Wtop_of_bounded_derivatives
#print axioms EAS.HomogeneousEmbedding.schwartz_low_Wtop
