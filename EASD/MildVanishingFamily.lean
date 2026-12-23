import EASD.MildClassicalLift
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
variable {T ε : ℝ} (hT : 0 ≤ T) [NeZero n] (hk : (n : ℝ) < 2 * k)
variable {σ δ : ℝ} (hs : 0 < σ) (hd : σ < n) (hε : 0 < ε)
    (μ : Mollifier n) (hδ : 0 < δ)
    {u : Path (StateSpace n (k+1)) T} {v w : Path (StateSpace n ((k+1)+2)) T}

theorem vanishing_family (Z : StateSpace n (k+1)) (hp : NonnegativeData Z) :
    ∃ T : ℝ, ∃ ht : 0 < T, ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∃ he : ∀ j, 0 < e j, ∃ U : ℕ → Path (StateSpace n (k+1)) T, ∀ j,
        e j ≤ 1 ∧ Viscous hk hs hd (he j) ht.le (mollifyState μ (he j) Z) (U j) ∧
        (∀ s, initialSize (U j s) ≤ 2*initialSize Z) ∧
        ‖U j‖ ≤ (1+n:ℝ) * (2*initialSize Z) := by
  obtain ⟨T,ht,h⟩ := uniform_viscous_existence hk hs hd μ Z hp
  let e := fun j : ℕ => 1 / ((j : ℝ) + 1)
  have he (j : ℕ) : 0 < e j := by unfold e; positivity
  choose U hU using fun j => (h (he j)).exists
  refine ⟨T,ht,e,tendsto_one_div_add_atTop_nhds_zero_nat,he,U,fun j => ?_⟩
  refine ⟨(div_le_self zero_le_one (by simp)),(hU j).1,(hU j).2,?_⟩
  have ha := zero_le_one.trans (initial_one Z)
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro s
  exact (state_le_exact (U j s)).trans (mul_le_mul_of_nonneg_left ((hU j).2 s) (by positivity))

end
end EAS.Mild
#print axioms EAS.Mild.vanishing_family

