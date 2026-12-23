import EASD.ViscousProjection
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
    {u : Path (StateSpace n (k+1)) T} {v : Path (StateSpace n (k+1)) T}

structure TimeBounds (hT : 0 ≤ T) (u v : Path (StateSpace n (k+1)) T) (C : ℝ) : Prop where
  rate : ∀ t ∈ Icc (0:ℝ) T, HasDerivWithinAt (curve hT u) (curve hT v t) (Icc 0 T) t
  bound : ∀ s, ‖lowDensity n k (k-1) (by omega) (v s)‖ + ‖lowVelocity n k (v s)‖ ≤ C
  density : ∀ s r, ‖lowDensity n k (k-1) (by omega) (u s) -
    lowDensity n k (k-1) (by omega) (u r)‖ ≤ C * ‖s.val - r.val‖
  velocity : ∀ s r, ‖lowVelocity n k (u s) - lowVelocity n k (u r)‖ ≤ C * ‖s.val - r.val‖

include hk hs hd in
theorem uniform_time_bounds (M : ℝ) (hm : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {T ε δ : ℝ} (hT : 0 ≤ T) (hε : 0 < ε) (hδ : 0 < δ)
      (Z : StateSpace n (k+1)) {u : Path (StateSpace n (k+1)) T},
      Viscous hk hs hd hε hT (mollifyState μ hδ Z) u → ‖u‖ ≤ M → ε ≤ 1 →
      TimeBounds hT u (ratePath (Nat.succ_pos k) (orderBound hk) hs hd μ ε u) C := by
  let A := density_rate_bound hk hs hd μ M hm
  let B := velocity_rate_bound hk hs hd μ M hm
  refine ⟨A.choose+B.choose,add_nonneg A.choose_spec.1 B.choose_spec.1,?_⟩
  intro T ε δ hT he hd' Z u hu hm' he'
  let v := ratePath (Nat.succ_pos k) (orderBound hk) hs hd μ ε u
  have hr (t) (ht : t ∈ Icc (0:ℝ) T) := viscous_closed_rate hT hk hs hd he μ hd' Z hu ht
  have hs' := shiftPath_smooth hT (orderBound hk) (Nat.succ_pos k) hs hd he μ hd' Z hu
  have hb (s) := (u.norm_coe_le_norm s).trans hm'
  have ha (s) : ‖lowDensity n k (k-1) (by omega) (v s)‖ ≤ A.choose :=
    A.choose_spec.2 hs' s (hb s) ε he.le he'
  have hc (s) : ‖lowVelocity n k (v s)‖ ≤ B.choose :=
    B.choose_spec.2 hs' s (hb s) ε he.le he'
  exact ⟨hr,fun s => add_le_add (ha s) (hc s),
    @projected_lipschitz T hT (StateSpace n (k+1)) _ _ (stateNormed n (k+1)) _ _
      (lowDensity n k (k-1) (by omega)) u v hr _
      (fun s => (ha s).trans (le_add_of_nonneg_right B.choose_spec.1)),
    @projected_lipschitz T hT (StateSpace n (k+1)) _ _ (stateNormed n (k+1)) _ _
      (lowVelocity n k) u v hr _
      (fun s => (hc s).trans (le_add_of_nonneg_left A.choose_spec.1))⟩

end
end EAS.Mild
#print axioms EAS.Mild.uniform_time_bounds

