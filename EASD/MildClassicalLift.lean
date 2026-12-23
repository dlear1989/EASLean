import EASD.MildPointwiseLift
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

theorem mollified_classical_lift (Z : StateSpace n (k+1)) (hp : NonnegativeData Z) :
    ClassicalLift hk hs hd hε (mollifyState μ hδ Z) := by
  intro T hT u hu
  have hc := shiftPath_smooth hT (orderBound hk) (Nat.succ_pos k) hs hd hε μ hδ Z hu
  have hi : NonnegativeData (u ⟨0,le_rfl,hT⟩) := by
    rw [viscous_trace hk hs hd hu]
    exact mollified_nonnegative μ hδ hp
  let q := Classical.choice (spatial_of_orbit (orderBound hk) hc)
  let p := Classical.choice (mollified_pointwise hT hk hs hd hε μ hδ Z hu)
  obtain ⟨v,hv⟩ := higher_state_path (orderBound hk) hc q ((k+1)+2) (by omega)
  exact realized_pair hT hk u p hi v hv (mollified_evolution hT hk hs hd hε μ hδ Z hu hv)

theorem uniform_viscous_existence (Z : StateSpace n (k+1)) (hp : NonnegativeData Z) :
    ∃ τ : ℝ, ∃ ht : 0 < τ, ∀ {ε : ℝ} (hε : 0 < ε),
      ∃! u, Viscous hk hs hd hε ht.le (mollifyState μ hε Z) u ∧
        ∀ t, initialSize (u t) ≤ 2*initialSize Z := by
  obtain ⟨τ,ht,h⟩ := uniform_mollified_time hk hs hd Z μ
  exact ⟨τ,ht,fun {ε} hε => h hε (mollified_classical_lift hk hs hd hε μ hε Z hp)⟩

end
end EAS.Mild
#print axioms EAS.Mild.mollified_classical_lift
#print axioms EAS.Mild.uniform_viscous_existence

