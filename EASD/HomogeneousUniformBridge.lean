import EASD.HomogeneousUniform
import EASD.FrequencySplitReduction
import EASD.PositiveScale

open MeasureTheory FourierTransform SobolevSpace.VectorValued Filter Set
open scoped ENNReal Topology SchwartzMap

namespace EAS.HomogeneousEmbedding
noncomputable section

/-- Continuous linear projections to complex scalars preserve the mixed-exponent
weak derivative relation, with the canonical Lp representatives made explicit. -/
theorem mapped_weak_derivative {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {p q : ℝ≥0∞} (L : F →L[ℝ] ℂ) (u : Lp F p (volume : Measure (Point n)))
    (v : Lp F q (volume : Measure (Point n))) (a : List (Fin n))
    (h : HasWeakDerivativeOn ⊤ a u v) :
    HasWeakDerivativeOn ⊤ a (L.compLp u) (L.compLp v) := by
  apply (h.map L).congr_ae
  · simpa only [SobolevSpace.domainMeasure, TopologicalSpace.Opens.coe_top,
      Measure.restrict_univ, Function.comp_def] using (L.coeFn_compLp' u).symm
  · simpa only [SobolevSpace.domainMeasure, TopologicalSpace.Opens.coe_top,
      Measure.restrict_univ, Function.comp_def] using (L.coeFn_compLp' v).symm

/-- The embedding for real-valued bounded homogeneous data. -/
theorem bounded_homogeneous_real_uniform {n k : ℕ} [NeZero n] (hk : (n : ℝ) < 2 * k)
    (u : Lp ℝ ⊤ (volume : Measure (Point n)))
    (v : Fin n → Lp ℝ 2 (volume : Measure (Point n)))
    (hv : ∀ j, HasWeakDerivativeOn ⊤ (List.replicate k j) u (v j)) :
    ∃ b : Point n → ℝ, UniformContinuous b ∧ (u : Point n → ℝ) =ᵐ[volume] b := by
  obtain ⟨b, hb, hae⟩ := bounded_homogeneous_uniform hk (Complex.ofRealCLM.compLp u)
    (fun j => Complex.ofRealCLM.compLp (v j))
    (fun j => mapped_weak_derivative Complex.ofRealCLM u (v j) _ (hv j))
  refine ⟨fun x => (b x).re, Complex.reCLM.uniformContinuous.comp hb, ?_⟩
  filter_upwards [hae, Complex.ofRealCLM.coeFn_compLp u] with x hx hy
  have hid := congrArg Complex.re (hy.symm.trans hx)
  exact hid

/-- Every velocity in the complete Euclidean homogeneous graph has the uniformly
continuous representative needed by the article's initial-data approximation. -/
theorem velocity_uniform_representative {n k : ℕ} [NeZero n] (hk : (n : ℝ) < 2 * k)
    (U : EAS.MixedSobolev.VelocitySpace n k (Point n)) :
    ∃ b : Point n → Point n, UniformContinuous b ∧
      (U.val.1 : Point n → Point n) =ᵐ[volume] b := by
  apply EAS.FrequencyDecomposition.vector_uniform_representative
  intro i
  let L : Point n →L[ℝ] ℂ := Complex.ofRealCLM.comp (EuclideanSpace.proj i)
  let v : Fin n → Lp (Point n) 2 (volume : Measure (Point n)) :=
    fun j => U.val.2 (fun _ => j)
  have hv (j : Fin n) : HasWeakDerivativeOn ⊤ (List.replicate k j) U.val.1 (v j) := by
    have h := (EAS.MixedSobolev.mem_graph_iff_weak U.val).mp U.property (fun _ => j)
    simpa only [List.ofFn_const] using h
  obtain ⟨b, hb, hae⟩ := bounded_homogeneous_uniform hk (L.compLp U.val.1)
    (fun j => L.compLp (v j)) (fun j => mapped_weak_derivative L _ _ _ (hv j))
  refine ⟨fun x => (b x).re, Complex.reCLM.uniformContinuous.comp hb, ?_⟩
  filter_upwards [hae, L.coeFn_compLp U.val.1] with x hx hy
  have hid := congrArg Complex.re (hy.symm.trans hx)
  exact hid

end
end EAS.HomogeneousEmbedding

#print axioms EAS.HomogeneousEmbedding.bounded_homogeneous_real_uniform
#print axioms EAS.HomogeneousEmbedding.velocity_uniform_representative
