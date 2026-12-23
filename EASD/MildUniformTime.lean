import EASD.MildRealization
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






variable [NeZero n] {T ε σ : ℝ} (hk : (n : ℝ) < 2 * k)
    (hs : 0 < σ) (hd : σ < n)


theorem viscous_lifted_time :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : ℝ), 0 < A → ∀ {ε : ℝ} (hε : 0 < ε)
      (Z : StateSpace n (k+1)), initialSize Z ≤ A → ClassicalLift hk hs hd hε Z →
      ∃ ht : 0 < 1/(2*C*A), ∃! u, Viscous hk hs hd hε ht.le Z u ∧
        ∀ t, initialSize (u t) ≤ 2*A := by
  obtain ⟨C,hC,h⟩ := lifted_estimate hk hs hd
  refine ⟨C,hC,fun A hA {ε} hε Z hz hl => ?_⟩
  let τ := 1/(2*C*A)
  have ht : 0 < τ := by unfold τ; positivity
  let M := (1+n:ℝ)*(2*A)
  have hb (a : ℝ) (ha : 0 ≤ a) (hlt : a < τ) (u : Path (StateSpace n (k+1)) a)
      (hu : Viscous hk hs hd hε ha Z u) : ‖u‖ ≤ M := by
    apply (ContinuousMap.norm_le _ (by unfold M; positivity)).mpr
    intro t
    exact (state_le_exact (u t)).trans (mul_le_mul_of_nonneg_left
      (h hε ha Z hl u hu A hz t (t.property.2.trans hlt.le)) (by positivity))
  obtain ⟨w,hw⟩ := viscous_continuation (orderBound hk) (Nat.succ_pos k) hs hd hε ht.le
    (Z := Z) hb
  refine ⟨ht,w,⟨hw,fun t => h hε ht.le Z hl w hw A hz t t.property.2⟩,?_⟩
  intro u hu
  exact viscous_unique (orderBound hk) (Nat.succ_pos k) hs hd hε ht.le hu.1 hw

theorem uniform_mollified_time (d : StateSpace n (k+1)) (μ : Mollifier n) :
    ∃ τ : ℝ, ∃ ht : 0 < τ, ∀ {ε : ℝ} (hε : 0 < ε),
      ClassicalLift hk hs hd hε (mollifyState μ hε d) →
      ∃! u, Viscous hk hs hd hε ht.le (mollifyState μ hε d) u ∧
        ∀ t, initialSize (u t) ≤ 2*initialSize d := by
  obtain ⟨C,hC,h⟩ := viscous_lifted_time hk hs hd
  have ha := lt_of_lt_of_le zero_lt_one (initial_one d)
  refine ⟨1/(2*C*initialSize d),by positivity,fun {ε} hε hl => ?_⟩
  exact (h (initialSize d) ha hε _ (initial_mollify_le μ hε d) hl).choose_spec

end
end EAS.Mild
#print axioms EAS.Mild.viscous_lifted_time
#print axioms EAS.Mild.uniform_mollified_time