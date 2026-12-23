import EASD.MildHigherState
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace EAS.Mild
noncomputable section
variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
variable {ε B C : ℝ} (K : Kernel X ε B) (L : Kernel Y ε C)
    (P : X →L[ℝ] Z) (Q : Y →L[ℝ] Z)


theorem solves_transfer {T : ℝ} (hT : 0 ≤ T) (hc : Compatible K L P Q)
    (hi : Function.Injective Q) {f u : Path X T} {g v : Path Y T}
    (hf : Related P Q f g) (he : Related P Q u v) (hu : K.Solves hT f u) :
    L.Solves hT g v := by
  have hh := step_related K L P Q hT hc hf he
  rw [(K.solves_iff hT _ _).mp hu] at hh
  exact (L.solves_iff hT _ _).mpr (ContinuousMap.ext fun s => hi ((hh s).symm.trans (he s)))

open SobolevSpace.Approximation Filter
open PDE HeatEquation.WholeSpace
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace EAS.MixedSobolev EAS.DataApproximation
open EAS.HomogeneousEmbedding EAS.HomogeneousInterpolation EAS.UniformTime
local notation "Pt" => EAS.MixedSobolev.Point
open scoped ENNReal Sobolev Topology

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1100000
variable {n k m : ℕ} {t : ℝ}
open scoped Convolution

attribute [local instance] stateNormed
local instance (n k : ℕ) (T : ℝ) : NormedSpace ℝ (Path (StateSpace n k) T) :=
  @pathNormed (StateSpace n k) _ (stateNormed n k) T
variable {T σ : ℝ} (hT : 0 ≤ T) [NeZero n] (hk : (n : ℝ) < 2 * k) (hk0 : 0 < k)
    (hs : 0 < σ) (hd : σ < n) (hε : 0 < ε)
    (μ : Mollifier n) {δ : ℝ} (hδ : 0 < δ)


variable (hm : (n : ℝ) < 2 * m) (hm0 : 0 < m)

theorem higher_mild {D : StateSpace n k} {W : StateSpace n m}
    (he : observe n k D = observe n m W)
    {u : Path (StateSpace n k) T} {v : Path (StateSpace n m) T}
    (hv : ∀ s, observe n k (u s) = observe n m (v s))
    (hu : (easKernel hk0 hk hs hd hε).Solves hT (freePath hk ε T D) u) :
    (easKernel hm0 hm hs hd hε).Solves hT (freePath hm ε T W) v :=
  solves_transfer (easKernel hk0 hk hs hd hε) (easKernel hm0 hm hs hd hε)
    (observe n k) (observe n m) hT (eas_compatible hk hm hk0 hm0 hs hd hε)
    (observe_injective n m) (free_related hk hm he ε T) hv hu

theorem mollified_persistence (Z : StateSpace n k) (hr : k ≤ m)
    {u : Path (StateSpace n k) T}
    (hu : (easKernel hk0 hk hs hd hε).Solves hT (freePath hk ε T (mollifyState μ hδ Z)) u) :
    ∃ W : StateSpace n m, observe n k (mollifyState μ hδ Z) = observe n m W ∧
    ∃ v : Path (StateSpace n m) T,
      (easKernel hm0 hm hs hd hε).Solves hT (freePath hm ε T W) v ∧
      ∀ s, observe n k (u s) = observe n m (v s) := by
  have h := shiftPath_smooth hT hk hk0 hs hd hε μ hδ Z hu
  exact (lift_observe μ hδ m hr Z).elim fun W hw =>
    ⟨W,hw,(spatial_of_orbit hk h).elim fun q =>
      (higher_state_path hk h q m hr).elim fun v hv =>
        ⟨v,higher_mild hT hk hk0 hs hd hε hm hm0 hw hv hu,hv⟩⟩

end
end EAS.Mild
#print axioms EAS.Mild.solves_transfer
#print axioms EAS.Mild.higher_mild
#print axioms EAS.Mild.mollified_persistence