import EASD.SobolevMollification
import PDE.Spaces.Sobolev.Approximation.VectorValued.Mollification.WeakDerivatives

open MeasureTheory SobolevSpace SobolevSpace.Approximation Set Filter
open scoped ENNReal Topology

namespace EAS.DataApproximation

/-- Top-order derivative error, with the original vector norm in the codomain. -/
noncomputable def homogeneousError {n k : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (v : EuclideanSpace ℝ (Fin n) → F)
    (g : (Fin k → Fin n) → EuclideanSpace ℝ (Fin n) → F) : ℝ≥0∞ :=
  ∑ a, eLpNorm (fun x => PDE.iteratedPartialDeriv (List.ofFn a) v x - g a x) 2 volume

/-- L∞ plus homogeneous top-order approximation using one actual vector convolution.
Uniform continuity is explicit: its deduction from bounded homogeneous Sobolev
membership is a separate embedding theorem. No L² hypothesis is imposed on u. -/
theorem homogeneous_approximation {n k : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [MeasurableSpace F]
    (μ : Mollifier n) (u : EuclideanSpace ℝ (Fin n) → F)
    (hu : UniformContinuous u)
    (htop : ∀ a : Fin k → Fin n, ∃ g : EuclideanSpace ℝ (Fin n) → F,
      MemLp g 2 volume ∧
      SobolevSpace.VectorValued.HasWeakDerivativeOn ⊤ (List.ofFn a) u g) :
    ∃ g : (Fin k → Fin n) → EuclideanSpace ℝ (Fin n) → F,
      (∀ a, MemLp (g a) 2 volume ∧
        SobolevSpace.VectorValued.HasWeakDerivativeOn ⊤ (List.ofFn a) u (g a)) ∧
      (∀ ε : ℝ, 0 < ε → ContDiff ℝ (⊤ : ℕ∞) (mollifyVector μ ε u)) ∧
      (∀ ε : ℝ, 0 < ε → ∀ a,
        eLpNorm (PDE.iteratedPartialDeriv (List.ofFn a) (mollifyVector μ ε u)) 2 volume ≤
          eLpNorm (g a) 2 volume) ∧
      Tendsto (fun ε => eLpNorm (fun x => mollifyVector μ ε u x - u x) ⊤ volume +
        homogeneousError (mollifyVector μ ε u) g)
        (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
  choose g hg hw using htop
  refine ⟨g, fun a => ⟨hg a, hw a⟩,
    fun ε hε => mollifyVector_contDiff_of_pos μ hε u hu.continuous.locallyIntegrable, ?_, ?_⟩
  · intro ε hε a
    rw [SobolevSpace.VectorValued.iteratedPartialDeriv_mollifyVector_eq μ hε (hw a)]
    exact MollifyLp.eLpNorm_mollifyVector_le μ hε (by norm_num) (hg a)
  · have hconv (a : Fin k → Fin n) :
        Tendsto (fun ε => eLpNorm
          (fun x => PDE.iteratedPartialDeriv (List.ofFn a) (mollifyVector μ ε u) x - g a x)
          2 volume) (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
      apply (tendsto_eLpNorm_mollifyVector_sub μ (by norm_num) (hg a)).congr'
      filter_upwards [self_mem_nhdsWithin] with ε hε
      rw [SobolevSpace.VectorValued.iteratedPartialDeriv_mollifyVector_eq μ hε (hw a)]
    simpa [homogeneousError] using
      (mollifyVector_Linfty μ hu).add (tendsto_finsetSum Finset.univ (fun a _ => hconv a))

end EAS.DataApproximation

#print axioms EAS.DataApproximation.homogeneous_approximation
