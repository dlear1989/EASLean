import EASD.LifeTranslation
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

def translateField {E : Type*} (f : Pt n → E) (z : Pt n) (x : Pt n) := f (x+z)

omit [NeZero n] in
theorem translate_force (σ : ℝ) (r : Pt n → ℝ) (u : Pt n → Pt n) (z x : Pt n) :
    physicalAlignment σ (translateField r z) (translateField u z) x =
    physicalAlignment σ r u (x+z) := by
  unfold physicalAlignment
  rw [← integral_add_right_eq_self (alignmentIntegrand σ r u (x+z)) z]
  apply integral_congr_ae
  filter_upwards with y
  simp only [alignmentIntegrand,translateField,add_sub_add_right_eq_sub]

include hk
theorem EulerPath.gap_lip (z : Pt n) (t : ℝ) :
    LipschitzWith ⟨c.H t*‖z‖,mul_nonneg (c.jet_pos hk t).2 (norm_nonneg _)⟩
      (shiftGap (c.V t) z) := by
  have he (x) : HasFDerivAt (shiftGap (c.V t) z) (c.uJet t (x+z) - c.uJet t x) x :=
    inc_fderiv (f:=c.V) (t:=t) z ((c.spaceV _).differentiable (by norm_num)) x
  refine lipschitzWith_of_nnNorm_fderiv_le (fun x => (he x).differentiableAt) ?_
  intro x
  change ‖fderiv ℝ (shiftGap (c.V t) z) x‖ ≤ c.H t*‖z‖
  rw [(he x).fderiv]
  have hh := (c.DV_lip hk t).dist_le_mul (x+z) x
  rw [dist_eq_norm,dist_eq_norm,add_sub_cancel_left] at hh
  exact hh

theorem EulerPath.gap_speed (z : Pt n) (t : ℝ) (x : Pt n) :
    ‖shiftGap (c.V t) z x‖ ≤ c.G t*‖z‖ := by
  have hh := (c.V_lip hk t).dist_le_mul (x+z) x
  rw [dist_eq_norm,dist_eq_norm,add_sub_cancel_left] at hh
  exact hh

end
end EAS.Mild
#print axioms EAS.Mild.translate_force
#print axioms EAS.Mild.EulerPath.gap_lip
#print axioms EAS.Mild.EulerPath.gap_speed

