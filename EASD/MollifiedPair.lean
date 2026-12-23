import EASD.ViscousPair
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




variable [NeZero n] (hk : (n : ℝ) < 2 * k) (hm : (n : ℝ) < 2 * m)
variable {σ ε : ℝ} (hk0 : 0 < k) (hm0 : 0 < m) (hs : 0 < σ) (hd : σ < n) (hε : 0 < ε)


variable (μ : Mollifier n) {δ : ℝ} (hδ : 0 < δ)
omit [NeZero n] in
theorem lift_observe (r : ℕ) (hr : k ≤ r) (Z : StateSpace n k) :
    ∃ W : StateSpace n r, observe n k (mollifyState μ hδ Z) = observe n r W := by
  obtain ⟨W,h1,h2⟩ := lift_state μ hδ r hr Z
  refine ⟨W,?_⟩
  rw [observe_apply,observe_apply,Prod.mk.injEq]
  refine ⟨?_,h2.symm⟩
  unfold massClass
  rw [h1]

theorem mollified_pair (hr : k ≤ m) (Z : StateSpace n k) :
    ∃ W : StateSpace n m, observe n k (mollifyState μ hδ Z) = observe n m W ∧
    ∃ T : ℝ, ∃ ht : 0 < T, ∃ (u : Path (StateSpace n k) T) (v : Path (StateSpace n m) T),
      (easKernel hk0 hk hs hd hε).Solves ht.le (freePath hk ε T (mollifyState μ hδ Z)) u ∧
      (easKernel hm0 hm hs hd hε).Solves ht.le (freePath hm ε T W) v ∧
      ∀ t, observe n k (u t) = observe n m (v t) :=
  (lift_observe μ hδ m hr Z).imp fun _ h => ⟨h,viscous_pair hk hm hk0 hm0 hs hd hε h⟩

theorem mollified_plus_two (Z : StateSpace n k) :
    let hm : (n : ℝ) < 2 * ((k + 2 : ℕ) : ℝ) := by push_cast; linarith
    ∃ W : StateSpace n (k+2), observe n k (mollifyState μ hδ Z) = observe n (k+2) W ∧
    ∃ T : ℝ, ∃ ht : 0 < T, ∃ (u : Path (StateSpace n k) T) (v : Path (StateSpace n (k+2)) T),
      (easKernel hk0 hk hs hd hε).Solves ht.le (freePath hk ε T (mollifyState μ hδ Z)) u ∧
      (easKernel (by omega) hm hs hd hε).Solves ht.le (freePath hm ε T W) v ∧
      ∀ t, observe n k (u t) = observe n (k+2) (v t) :=
  mollified_pair (m := k+2) hk (by push_cast; linarith) hk0 (by omega) hs hd hε μ hδ
    (by omega) Z

end
end EAS.Mild
#print axioms EAS.Mild.lift_observe
#print axioms EAS.Mild.mollified_pair
#print axioms EAS.Mild.mollified_plus_two