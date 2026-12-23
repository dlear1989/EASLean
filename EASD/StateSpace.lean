import EASD.DensityGraphMollification
import EASD.DensitySpaceBridge
import EASD.HomogeneousGraphMollification
import Mathlib.Topology.ContinuousMap.Compact

open MeasureTheory TopologicalSpace Set Filter
open SobolevSpace.Approximation
open scoped ENNReal Topology

namespace EAS.MixedSobolev
noncomputable section

/-- The spatial space used by the article's fixed point. -/
abbrev StateSpace (n m : ℕ) :=
  DensitySpace n m × VelocitySpace n (m + 1) (Point n)

/-- The article's continuous-in-time Banach space on a compact interval. -/
abbrev PathSpace (n m : ℕ) (T : ℝ) := C(Icc (0 : ℝ) T, StateSpace n m)

/-- Completeness includes the mixed homogeneous velocity space. -/
theorem state_complete (n m : ℕ) : CompleteSpace (StateSpace n m) := inferInstance

/-- The exact continuous-time space is complete, before estimating the PDE map. -/
theorem path_complete (n m : ℕ) (T : ℝ) : CompleteSpace (PathSpace n m T) := inferInstance

/-- Use one kernel and one scale for density and velocity. -/
def mollifyState {n m : ℕ} (μ : Mollifier n) {ε : ℝ} (hε : 0 < ε)
    (U : StateSpace n m) : StateSpace n m :=
  (mollifyDensity μ hε U.1, mollifyVelocity μ hε U.2)

/-- The product data norm is contractive under the common regularization. -/
theorem norm_mollifyState_le {n m : ℕ} (μ : Mollifier n) {ε : ℝ} (hε : 0 < ε)
    (U : StateSpace n m) : ‖mollifyState μ hε U‖ ≤ ‖U‖ := by
  exact max_le_max (norm_mollifyDensity_le μ hε U.1) (norm_mollifyVelocity_le μ hε U.2)

/-- Convergence in the spatial Banach norm, with the representative condition explicit. -/
theorem mollifyState_tendsto {n m : ℕ} (μ : Mollifier n) (U : StateSpace n m)
    (u : Point n → Point n) (huU : (U.2.val.1 : Point n → Point n) =ᵐ[volume] u)
    (hu : UniformContinuous u)
    (ε : ℕ → ℝ) (hε : ∀ i, 0 < ε i) (hε0 : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun i => mollifyState μ (hε i) U) atTop (𝓝 U) :=
  (mollifyDensity_tendsto μ U.1 ε hε hε0).prodMk_nhds
    (mollifyVelocity_tendsto μ U.2 u huU hu ε hε hε0)

/-- The earlier representative-level article data actually inhabit this complete space.
No L² assumption is introduced on the velocity itself. -/
theorem exists_state {n m : ℕ}
    (ρH : SobolevSpace.GlobalSobolevSpace n m 2)
    (ρW : SobolevSpace.GlobalSobolevSpace n 1 1) (heq : ρW.toFun = ρH.toFun)
    (u : Point n → Point n) (hu : MemLp u ⊤ volume)
    (g : (Fin (m + 1) → Fin n) → Point n → Point n)
    (hg : ∀ a, MemLp (g a) 2 volume)
    (hw : ∀ a, SobolevSpace.VectorValued.HasWeakDerivativeOn ⊤ (List.ofFn a) u (g a)) :
    ∃ U : StateSpace n m,
      (densityBase 2 U.1.val.1 : Point n → ℝ) =ᵐ[volume] ρH.toFun ∧
      (U.2.val.1 : Point n → Point n) =ᵐ[volume] u ∧
      ∀ a, (U.2.val.2 a : Point n → Point n) =ᵐ[volume] g a := by
  obtain ⟨R, hR, _⟩ := exists_densitySpace ρH ρW heq
  obtain ⟨V, hV, hgV⟩ := exists_velocitySpace u hu g hg hw
  exact ⟨(R, V), hR, hV, hgV⟩

end
end EAS.MixedSobolev

#print axioms EAS.MixedSobolev.path_complete
#print axioms EAS.MixedSobolev.mollifyState_tendsto
#print axioms EAS.MixedSobolev.exists_state
