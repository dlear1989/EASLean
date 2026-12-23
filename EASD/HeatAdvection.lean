import EASD.HeatGainBound
import EASD.HeatDifference
open SobolevSpace.Approximation Filter
open PDE HeatEquation.WholeSpace
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace EAS.MixedSobolev EAS.DataApproximation
open EAS.HomogeneousEmbedding EAS.HomogeneousInterpolation EAS.UniformTime
local notation "Pt" => EAS.MixedSobolev.Point
open scoped ENNReal Sobolev Topology
namespace EAS.Mild
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 650000
variable {n k m : ℕ} {t : ℝ}

abbrev Advection (n k : ℕ) := VField n k →L[ℝ] VField n k →L[ℝ] LowerField n k

theorem advected_bound (B : Advection n k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : PosTime, ∀ U V : VField n k,
      ‖gainHeat n k t.property (B U V)‖ ≤ C * (1 + t.val ^ (-(1/2 : ℝ))) * ‖U‖ * ‖V‖ := by
  obtain ⟨P,hP,hp⟩ := gainHeat_bound n k
  obtain ⟨Q,hQ,hq⟩ := bilinear_constant B
  refine ⟨P*Q, mul_nonneg hP hQ, ?_⟩
  intro t U V
  have ht : 0 < t.val := t.property
  apply (hp ht (B U V)).trans
  apply (mul_le_mul_of_nonneg_left (hq U V) (by positivity :
    0 ≤ P * (1 + t.val ^ (-(1/2 : ℝ))))).trans
  exact le_of_eq (by ring)

variable [NeZero n] (hk : (n : ℝ) < 2 * k)
def advected (hk : (n : ℝ) < 2 * k) (B : Advection n k) : TransportFamily (VField n k) where
  op t := post (gainHeat n k t.property) B
  continuous := by
    have hc := (gainHeat_continuous hk).comp
      (continuous_fst.prodMk ((bilinear_continuous B).comp continuous_snd))
    exact hc
  C := (advected_bound B).choose
  nonneg := (advected_bound B).choose_spec.1
  bound := (advected_bound B).choose_spec.2

theorem advected_ae (B : Advection n k) (t : PosTime) (U V : VField n k) :
    ⇑((advected hk B).op t U V).val.1 =ᵐ[volume] gaussianFlow t.val (B U V).val.1 :=
  gainHeat_base t.property (B U V)

variable {σ ε : ℝ} (hk0 : 0 < k) (hs : 0 < σ) (hd : σ < n) (hε : 0 < ε)
theorem solution_of_advection (B : Advection n k) {M : ℝ} (hM : 0 ≤ M) :
    ∃ T : ℝ, ∃ ht : 0 < T, ∀ Z : StateSpace n k, ‖Z‖ ≤ M →
      ∃! u : Path (StateSpace n k) T, ‖u‖ ≤ 2*M ∧
        (mixedKernel hk0 hk hs hd (advected hk B) hε).Solves ht.le (freePath hk ε T Z) u ∧
        u ⟨0,le_rfl,ht.le⟩ = Z :=
  mixed_solution hk0 hk hs hd (advected hk B) hε hM

end
end EAS.Mild
#print axioms EAS.Mild.advected_bound
#print axioms EAS.Mild.advected
#print axioms EAS.Mild.advected_ae
#print axioms EAS.Mild.solution_of_advection