import PDE.Spaces.Sobolev.GraphSpace.Operators.WeakConvergence
import EASD.ViscousAscoli
import EASD.MildDerivativePath
import EASD.NearRepresentatives
open SobolevSpace.Approximation Filter
open PDE HeatEquation.WholeSpace
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace EAS.MixedSobolev EAS.DataApproximation
open EAS.HomogeneousEmbedding EAS.HomogeneousInterpolation EAS.UniformTime
local notation "Pt" => EAS.MixedSobolev.Point
open scoped ENNReal Sobolev Topology
namespace EAS.Mild
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1100000
variable {n k m : ℕ} {t : ℝ}
open scoped Convolution

attribute [local instance] stateNormed
local instance (n k : ℕ) (T : ℝ) : NormedSpace ℝ (Path (StateSpace n k) T) :=
  @pathNormed (StateSpace n k) _ (stateNormed n k) T
variable {T ε : ℝ} (hT : 0 ≤ T) 
variable {u : Path (StateSpace n k) T}
variable {Z W : StateSpace n k}

open PDE.Analysis.WeakCompactness

theorem weak_modulus {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : H →L[ℝ] E) (hi : Function.Injective A) (L : H →L[ℝ] ℝ)
    (M : ℝ) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : H, ‖x‖ ≤ M → ‖A x‖ < δ → ‖L x‖ < ε := by
  by_contra! h
  choose f hf hg hl using fun j : ℕ => h (1/((j:ℝ)+1)) (by positivity)
  have hb : Bornology.IsBounded (range f) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨M,?_⟩
    rintro _ ⟨j,rfl⟩
    exact hf j
  have ha : Tendsto (fun j => A (f j)) atTop (𝓝 (A 0)) := by
    rw [map_zero]
    exact squeeze_zero_norm (fun j => (hg j).le) tendsto_one_div_add_atTop_nhds_zero_nat
  have hw := tendsto_of_injective_map A hi f 0 hb
    (((toWeakSpaceCLM ℝ E).continuous.tendsto (A 0)).comp ha)
  have hx : Tendsto (fun j => L (f j)) atTop (𝓝 (L 0)) := tendsto_evaluation hw L
  have hy := ge_of_tendsto hx.norm (Eventually.of_forall hl)
  simp only [map_zero,norm_zero,not_le.mpr he] at hy

end
end EAS.Mild
#print axioms EAS.Mild.weak_modulus

