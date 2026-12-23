import EASD.LifeIncrement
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
def EulerPath.pRate (M t : ℝ) :=
  M*((n:ℝ)*c.H t) + c.P t*((n:ℝ)*c.G t) + c.P t*c.G t

include hk
theorem EulerPath.P_pos (t : ℝ) : 0 ≤ c.P t :=
  (norm_nonneg (fderiv ℝ (c.R t) 0)).trans (c.P_le hk t 0)

theorem EulerPath.R_lip (t : ℝ) :
    LipschitzWith ⟨c.P t,c.P_pos hk t⟩ (c.R t) :=
  lipschitzWith_of_nnNorm_fderiv_le ((c.spaceR _).differentiable one_ne_zero)
    (c.P_le hk t)

theorem EulerPath.P_inc (j : t ∈ Icc (0:ℝ) T) (hb : ∀ x, |c.rho t x| ≤ M)
    (z x : Pt n) :
    ‖material (incSpace c.rho z) (incSpace (rhoRate c.rho c.vel) z) c.vel t x‖ ≤
      c.pRate M t * ‖z‖ := by
  have hp := c.P_pos hk t
  have hM := (abs_nonneg _).trans (hb x)
  have he (y) : material c.rho (rhoRate c.rho c.vel) c.vel t y =
      -(c.rho t y * PDE.divergence (c.vel t) y) := by
    unfold material rhoRate driftR
    ring
  have hr : c.R t = c.rho t := by unfold EulerPath.R; rw [pin_eq c.positive.le j]
  have hv : c.V t = c.vel t := by unfold EulerPath.V; rw [pin_eq c.positive.le j]
  have hl := (c.R_lip hk t).dist_le_mul (x+z) x
  have hu := (c.V_lip hk t).dist_le_mul (x+z) x
  have hd := (c.div_lip hk t).dist_le_mul (x+z) x
  rw [hr,dist_eq_norm,dist_eq_norm,add_sub_cancel_left] at hl
  rw [hv,dist_eq_norm,dist_eq_norm,add_sub_cancel_left] at hu hd
  have hf := c.P_le hk t (x+z)
  rw [hr] at hf
  unfold EulerPath.pRate
  apply inc_material z ((c.spaceR t).differentiable one_ne_zero) x hf hu
  rw [he,he,neg_sub_neg,norm_sub_rev,show c.rho t (x+z) * PDE.divergence (c.vel t) (x+z) -
    c.rho t x * PDE.divergence (c.vel t) x =
    c.rho t (x+z) * (PDE.divergence (c.vel t) (x+z) - PDE.divergence (c.vel t) x) +
    (c.rho t (x+z) - c.rho t x) * PDE.divergence (c.vel t) x by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,add_mul,mul_assoc M]
  change _ ≤ c.P t * ‖z‖ at hl
  exact add_le_add (mul_le_mul (hb _) hd (norm_nonneg _) hM)
    ((mul_le_mul hl (c.div_bound hk j x) (abs_nonneg _) (by positivity)).trans
      (le_of_eq (by ring)))

end
end EAS.Mild
#print axioms EAS.Mild.EulerPath.P_pos
#print axioms EAS.Mild.EulerPath.R_lip
#print axioms EAS.Mild.EulerPath.P_inc

