import EASD.MildShiftMap
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace EAS.Mild
noncomputable section
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
variable {T S a ε B : ℝ} (K : Kernel X ε B) (hT : 0 ≤ T) (hS : 0 ≤ S)
    (ha : 0 ≤ a) (he : a + S ≤ T)



variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

theorem Kernel.transport_solution (P : X →L[ℝ] Y) (hp : Function.Injective P)
    (Q : Y →L[ℝ] Y) (L : X →L[ℝ] X) (hl : ∀ x, P (L x) = Q (P x))
    (hc : ∀ r, 0 < r → ∀ x y, Q (P x) = P y →
      Q (P (K.op r x x)) = P (K.op r y y))
    {f g u v : Path X T} (hf : ∀ t, Q (P (f t)) = P (g t))
    (hu : K.Solves hT f u) (hv : ∀ t, L (u t) = v t) : K.Solves hT g v := by
  have he : Related (Q.comp P) P u v := fun t => (hl _).symm.trans (congrArg P (hv t))
  have hh := step_related K K (Q.comp P) P hT hc (f := f) (g := g) hf he
  rw [(K.solves_iff hT _ _).mp hu] at hh
  apply (K.solves_iff hT _ _).mpr
  exact ContinuousMap.ext fun t => hp ((hh t).symm.trans (he t))

open SobolevSpace.Approximation Filter
open PDE HeatEquation.WholeSpace
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace EAS.MixedSobolev EAS.DataApproximation
open EAS.HomogeneousEmbedding EAS.HomogeneousInterpolation EAS.UniformTime
local notation "Pt" => EAS.MixedSobolev.Point
open scoped ENNReal Sobolev Topology
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 850000
variable {n k : ℕ} (a : Pt n) [NeZero n] (hk : (n : ℝ) < 2 * k) (hk0 : 0 < k)
    {σ : ℝ} (hs : 0 < σ) (hd : σ < n) (hε : 0 < ε)

def shiftPath (u : Path (StateSpace n k) T) (a : Pt n) : Path (StateSpace n k) T :=
  ⟨fun s => shiftState (u s) a,(stateTranslation n k a).continuous.comp u.continuous⟩

theorem shift_solves {Z : StateSpace n k} {u : Path (StateSpace n k) T}
    (hu : (easKernel hk0 hk hs hd hε).Solves hT (freePath hk ε T Z) u) :
    (easKernel hk0 hk hs hd hε).Solves hT (freePath hk ε T (shiftState Z a)) (shiftPath u a) :=
  (easKernel hk0 hk hs hd hε).transport_solution hT (observe n k) (observe_injective n k)
    (shiftBase a) (stateTranslation n k a) (fun z => observe_shift z a)
    (translated_kernel a hk hk0 hs hd hε) (translated_free a hk hε (observe_shift Z a).symm T)
    hu (fun _ => rfl)

end
end EAS.Mild
#print axioms EAS.Mild.Kernel.transport_solution
#print axioms EAS.Mild.shiftPath
#print axioms EAS.Mild.shift_solves