import EASD.MildContinuation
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


variable {T U : ℝ} (hT : 0 ≤ T) (hU : 0 ≤ U)


theorem viscous_continuation {Z : StateSpace n k} {M : ℝ}
    (bound : ∀ a : ℝ, ∀ ha : 0 ≤ a, a < T → ∀ u : Path (StateSpace n k) a,
      (easKernel hk0 hk hs hd hε).Solves ha (freePath hk ε a Z) u → ‖u‖ ≤ M) :
    ∃ w : Path (StateSpace n k) T,
      (easKernel hk0 hk hs hd hε).Solves hT (freePath hk ε T Z) w :=
  (easKernel hk0 hk hs hd hε).continue_bounded hT (freePath hk ε T Z)
    ((freePath_norm hk ε T Z).trans (le_max_left ‖Z‖ M))
    (fun a ha h u hu => (bound a ha h u hu).trans (le_max_right _ _))

theorem viscous_higher {Z : StateSpace n k} {W : StateSpace n m}
    (h : observe n k Z = observe n m W) {u : Path (StateSpace n k) T}
    (hu : (easKernel hk0 hk hs hd hε).Solves hT (freePath hk ε T Z) u)
    {M : ℝ} (bound : ∀ a : ℝ, ∀ ha : 0 ≤ a, ∀ hlt : a < T, ∀ v : Path (StateSpace n m) a,
      (easKernel hm0 hm hs hd hε).Solves ha (freePath hm ε a W) v →
      (∀ s, observe n k (shorten hlt.le u s) = observe n m (v s)) → ‖v‖ ≤ M) :
    ∃ v : Path (StateSpace n m) T,
      (easKernel hm0 hm hs hd hε).Solves hT (freePath hm ε T W) v ∧
      ∀ s, observe n k (u s) = observe n m (v s) := by
  have hb (a : ℝ) (ha : 0 ≤ a) (hlt : a < T) (v : Path (StateSpace n m) a)
      (hv : (easKernel hm0 hm hs hd hε).Solves ha (freePath hm ε a W) v) : ‖v‖ ≤ M :=
    bound a ha hlt v hv (fun s => viscous_common hk hm hk0 hm0 hs hd hε hT ha h hu hv
      ⟨s.val,s.property.1,s.property.2.trans hlt.le⟩ s rfl)
  exact (viscous_continuation hm hm0 hs hd hε hT hb).imp fun v hv =>
    ⟨hv,fun s => viscous_common hk hm hk0 hm0 hs hd hε hT hT h hu hv s s rfl⟩

end
end EAS.Mild
#print axioms EAS.Mild.viscous_continuation
#print axioms EAS.Mild.viscous_higher