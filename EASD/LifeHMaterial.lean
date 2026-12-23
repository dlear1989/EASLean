import EASD.LifeForceGap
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

omit [NeZero n] in
theorem vel_inc_material {r : ℝ → Pt n → ℝ} {v : ℝ → Pt n → Pt n}
    (σ : ℝ) (hv : Differentiable ℝ (v t)) (z x : Pt n) :
    material (incSpace v z) (incSpace (velRate σ r v) z) v t x =
      shiftGap (physicalAlignment σ (r t) (v t)) z x -
        fderiv ℝ (v t) (x+z) (shiftGap (v t) z x) := by
  unfold material
  rw [(inc_fderiv z hv x).fderiv,sub_apply]
  unfold shiftGap incSpace velRate
  rw [map_sub]
  abel

include hk
theorem EulerPath.inc_prod (t : ℝ) (z x y : Pt n) :
    ‖c.uJet t (x+z) (shiftGap (c.V t) z x) - c.uJet t (y+z) (shiftGap (c.V t) z y)‖ ≤
      2*c.G t*c.H t*‖z‖*‖x-y‖ := by
  have he : c.uJet t (x+z) (shiftGap (c.V t) z x) - c.uJet t (y+z) (shiftGap (c.V t) z y) =
      (c.uJet t (x+z) - c.uJet t (y+z)) (shiftGap (c.V t) z x) +
      c.uJet t (y+z) (shiftGap (c.V t) z x - shiftGap (c.V t) z y) := by
    rw [sub_apply,map_sub]
    abel
  have hl := (c.DV_lip hk t).dist_le_mul (x+z) (y+z)
  rw [dist_add_right,dist_eq_norm,dist_eq_norm] at hl
  change _ ≤ c.H t*‖x-y‖ at hl
  have hh := (c.gap_lip hk z t).dist_le_mul x y
  rw [dist_eq_norm,dist_eq_norm] at hh
  change _ ≤ c.H t*‖z‖*‖x-y‖ at hh
  obtain ⟨hg,hH⟩ := c.jet_pos hk t
  rw [he]
  refine (norm_add_le _ _).trans ?_
  have ha := ((c.uJet t (x+z)-c.uJet t (y+z)).le_opNorm _).trans
    (mul_le_mul hl (c.gap_speed hk z t x) (norm_nonneg _) (by positivity))
  have hb := ((c.uJet t (y+z)).le_opNorm _).trans
    (mul_le_mul (c.jet_le hk t _).1 hh (norm_nonneg _) hg)
  exact (add_le_add ha hb).trans (le_of_eq (by ring))

end
end EAS.Mild
#print axioms EAS.Mild.vel_inc_material
#print axioms EAS.Mild.EulerPath.inc_prod

