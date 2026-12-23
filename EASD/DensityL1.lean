import PDE.Spaces.Sobolev.Approximation.Mollification.LpApproximation

open MeasureTheory
open scoped ENNReal Topology

namespace EAS.DensityApproximation

/-- Apply the same approximation result to a density and every member of a family. -/
theorem density_and_rows
    {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {ι : Type*} (P : (X → ℝ) → Prop)
    (approx : ∀ f : X → ℝ, MemLp f 1 ν → P f)
    (ρ : X → ℝ) (g : ι → X → ℝ)
    (hρ : MemLp ρ 1 ν) (hg : ∀ j, MemLp (g j) 1 ν) :
    P ρ ∧ ∀ j, P (g j) :=
  ⟨approx ρ hρ, fun j => approx (g j) (hg j)⟩

/-- Explicit proposition replacing the inferred `def` of IFCA job 2590273. -/
theorem mollify_density_and_rows {n : ℕ} {ι : Type*}
    (μ : SobolevSpace.Approximation.Mollifier n)
    (ρ : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : ι → EuclideanSpace ℝ (Fin n) → ℝ)
    (hρ : MemLp ρ 1 volume) (hg : ∀ j, MemLp (g j) 1 volume) :
    Filter.Tendsto
      (fun ε => eLpNorm (fun x => SobolevSpace.Approximation.mollify μ ε ρ x - ρ x)
        1 volume) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) ∧
    ∀ j, Filter.Tendsto
      (fun ε => eLpNorm (fun x => SobolevSpace.Approximation.mollify μ ε (g j) x - g j x)
        1 volume) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
  exact density_and_rows _
    (fun f hf => SobolevSpace.Approximation.tendsto_eLpNorm_mollify_sub
      μ (p := 1) (by simp) hf) ρ g hρ hg

end EAS.DensityApproximation
