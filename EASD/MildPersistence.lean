import EASD.MildHighGrowth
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






open scoped Gradient Laplacian


variable [NeZero n] {T ε σ : ℝ} (hT : 0 ≤ T) (hk : (n : ℝ) < 2 * k)
    (u : Path (StateSpace n (k+1)) T)



variable (hm : (n : ℝ) < 2 * m)



variable (hs : 0 < σ) (hd : σ < n)

variable (hε : 0 < ε)
include hk in
theorem bounded_higher_paths (W : StateSpace n (m+1))
    (hr : ClassicalLift hm hs hd hε W) :
    ∃ M : ℝ, ∀ a : ℝ, ∀ ha : 0 ≤ a, ∀ hlt : a < T, ∀ v : Path (StateSpace n (m+1)) a,
      Viscous hm hs hd hε ha W v →
      (∀ s, observe n (k+1) (shorten hlt.le u s) = observe n (m+1) (v s)) → ‖v‖ ≤ M := by
  obtain ⟨L,hL,hb⟩ := coefficient_bound hk u
  obtain ⟨K,hK,hg⟩ := high_growth hm hs hd hL
  have hw := zero_le_one.trans (high_one W)
  refine ⟨L + highSize W * Real.exp (K*T),fun a ha hlt v hv he => ?_⟩
  have hl (s : Icc (0:ℝ) a) : coefficientSize hm (v s) ≤ L :=
    (coefficients_same hk hm (he s)).symm.trans_le
      (hb ⟨s.val,s.property.1,s.property.2.trans hlt.le⟩)
  obtain ⟨p,⟨q⟩,hp⟩ := hr a ha v hv
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro t
  have hh := hg ha hε.le v p q hp hl t
  rw [viscous_trace hm hs hd hv] at hh
  apply (state_le_high hm _ (hl t)).trans
  apply add_le_add le_rfl
  exact hh.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (t.property.2.trans hlt.le) hK)) hw)

theorem higher_persistence {Z : StateSpace n (k+1)} {W : StateSpace n (m+1)}
    (he : observe n (k+1) Z = observe n (m+1) W)
    (hu : Viscous hk hs hd hε hT Z u)
    (hr : ClassicalLift hm hs hd hε W) :
    ∃ v : Path (StateSpace n (m+1)) T, Viscous hm hs hd hε hT W v ∧
      ∀ s, observe n (k+1) (u s) = observe n (m+1) (v s) := by
  obtain ⟨M,hM⟩ := bounded_higher_paths hk u hm hs hd hε W hr
  exact viscous_higher (orderBound hk) (orderBound hm) (Nat.succ_pos k) (Nat.succ_pos m)
    hs hd hε hT he hu (M := M) hM

end
end EAS.Mild
#print axioms EAS.Mild.bounded_higher_paths
#print axioms EAS.Mild.higher_persistence