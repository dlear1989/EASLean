import EASD.LifeHMaterial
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

open scoped NNReal
variable {T : ℝ}

variable [NeZero n] {σ S L : ℝ} {Z : StateSpace n (k+1)}
    (hk : (n : ℝ) < 2 * k) (hs : 0 < σ) (hd : σ < n)

open SobolevSpace.GraphSpace.DifferenceQuotient
variable (c : EulerPath σ Z T)

variable {M : ℝ}
def EulerPath.hRate (M t : ℝ) := c.aRate M t + 3*c.G t*c.H t

include hk
theorem EulerPath.inc_bound (j : t ∈ Icc (0:ℝ) T) (z x : Pt n) :
    ‖fderiv ℝ (incSpace c.vel z t) x‖ ≤ c.H t*‖z‖ := by
  have he := (c.DV_lip hk t).dist_le_mul (x+z) x
  rw [dist_eq_norm,dist_eq_norm,add_sub_cancel_left] at he
  unfold EulerPath.uJet at he
  rw [pin_eq c.positive.le j] at he
  rw [(inc_fderiv z ((c.spaceV t).differentiable (by norm_num)) x).fderiv]
  exact he

include hs hd in
theorem EulerPath.double_inc (hp : NonnegativeData Z) (j : t ∈ Icc (0:ℝ) T)
    (hr : ∀ x, |c.rho t x| ≤ M) (z w x : Pt n) :
    ‖material (incSpace (incSpace c.vel z) w)
      (incSpace (incSpace (velRate σ c.rho c.vel) z) w) c.vel t x‖ ≤
      c.hRate M t*‖z‖*‖w‖ := by
  have hv := (c.spaceV t).differentiable (by norm_num)
  have he : c.V t = c.vel t := by unfold EulerPath.V; rw [pin_eq c.positive.le j]
  have ha : c.R t = c.rho t := by unfold EulerPath.R; rw [pin_eq c.positive.le j]
  have hf := c.force_gap hk hs hd hp (t:=t) (by rw [ha]; exact hr) z (x+w) x
  have hg := c.inc_prod hk t z (x+w) x
  rw [he,ha,add_sub_cancel_left] at hf
  unfold EulerPath.uJet at hg
  rw [pin_eq c.positive.le j,he,add_sub_cancel_left] at hg
  have hu := c.gap_speed hk w t x
  rw [he] at hu
  rw [show c.hRate M t*‖z‖ = (c.aRate M t+2*c.G t*c.H t)*‖z‖ +
      c.H t*‖z‖*c.G t by unfold EulerPath.hRate; ring]
  apply inc_material w (fun y => (inc_fderiv z hv y).differentiableAt) x
    (c.inc_bound hk j z _) hu
  rw [vel_inc_material σ hv,vel_inc_material σ hv,sub_sub_sub_comm]
  exact (norm_sub_le _ _).trans ((add_le_add hf hg).trans (le_of_eq (by ring)))

theorem EulerPath.hRate_cont (M : ℝ) : Continuous (c.hRate M) := by
  obtain ⟨hg,hh⟩ := c.jet_cont hk
  have hp := c.P_cont hk
  have hj := c.J_cont
  unfold EulerPath.hRate EulerPath.aRate
  fun_prop

include hs in
theorem EulerPath.hRate_pos (hM : 0 ≤ M) (t : ℝ) : 0 ≤ c.hRate M t := by
  obtain ⟨hg,hh⟩ := c.jet_pos hk t
  have hp := c.P_pos hk t
  have hj := c.J_pos t
  have hn : 0 ≤ nearMass n σ := near_mass_pos n σ
  unfold EulerPath.hRate EulerPath.aRate
  positivity

end
end EAS.Mild
#print axioms EAS.Mild.EulerPath.inc_bound
#print axioms EAS.Mild.EulerPath.double_inc
#print axioms EAS.Mild.EulerPath.hRate_cont
#print axioms EAS.Mild.EulerPath.hRate_pos

