import EASD.UniquePower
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

variable {σ M V : ℝ} {u : Pt n → Pt n} {ρ : Pt n → ℝ}

variable {A : ℝ≥0}
def kernelMass (σ M : ℝ) (ρ : Pt n → ℝ) (x y : Pt n) :=
  M * nearKernel σ (x-y) + |ρ y|

theorem gap_away (hs : 0 < σ) (hu : LipschitzWith A u)
    {x z y : Pt n} (hx : x ≠ y) (h : ‖x-y‖ ≤ ‖z-y‖) :
    ‖alignmentIntegrand σ ρ u x y - alignmentIntegrand σ ρ u z y‖ ≤
      ((σ + 1) * A * ‖x-z‖) *
        (‖x-y‖^(-σ)*|ρ y| + ‖z-y‖^(-σ)*|ρ y|) := by
  let a := ‖x-y‖^(-σ)
  let b := ‖z-y‖^(-σ)
  have ha : 0 ≤ a := by unfold a; positivity
  have hb : 0 ≤ b := by unfold b; positivity
  have he : alignmentIntegrand σ ρ u x y - alignmentIntegrand σ ρ u z y =
      ((a-b)*ρ y) • (u y-u x) + (b*ρ y) • (u z-u x) := by
    unfold alignmentIntegrand a b
    module
  have hl (s t) : ‖u s-u t‖ ≤ A * ‖t-s‖ := by
    simpa only [dist_eq_norm,norm_sub_rev s t] using hu.dist_le_mul s t
  rw [he]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg hb]
  apply (add_le_add (mul_le_mul_of_nonneg_left (hl y x) (by positivity))
    (mul_le_mul_of_nonneg_left (hl z x) (by positivity))).trans
  have hh : |a-b| * ‖x-y‖ ≤ σ * a * ‖x-z‖ := power_gap_dist hs hx h
  change _ ≤ ((σ+1)*A*‖x-z‖)*(a*|ρ y|+b*|ρ y|)
  have hh' := mul_le_mul_of_nonneg_right hh (show 0 ≤ |ρ y| * (A:ℝ) by positivity)
  linarith only [hh',show 0 ≤ a*|ρ y| * A*‖x-z‖ by positivity,
    show 0 ≤ σ*b*|ρ y| * A*‖x-z‖ by positivity]

theorem gap_majorant [NeZero n] (hs : 0 < σ) (hu : LipschitzWith A u) (hr : ∀ y, |ρ y| ≤ M)
    (x z : Pt n) : ∀ᵐ y ∂volume,
    ‖alignmentIntegrand σ ρ u x y - alignmentIntegrand σ ρ u z y‖ ≤
      ((σ + 1) * A * ‖x-z‖) * (kernelMass σ M ρ x y + kernelMass σ M ρ z y) := by
  filter_upwards [Measure.ae_ne (volume : Measure (Pt n)) x,Measure.ae_ne (volume : Measure (Pt n)) z]
    with y hx hz
  have hb (s : Pt n) : ‖s-y‖^(-σ)*|ρ y| ≤ kernelMass σ M ρ s y :=
    kernel_comparison hs.le s y (fun t => |ρ t|) M (abs_nonneg _) (fun _ => hr y)
  apply le_trans _ (mul_le_mul_of_nonneg_left (add_le_add (hb x) (hb z))
    (show 0 ≤ (σ+1)*A*‖x-z‖ by positivity))
  rcases le_total ‖x-y‖ ‖z-y‖ with h|h
  · exact gap_away hs hu hx.symm h
  · rw [norm_sub_rev,norm_sub_rev x z,add_comm (‖x-y‖^(-σ)*|ρ y|)]
    exact gap_away hs hu hz.symm h

end
end EAS.Mild
#print axioms EAS.Mild.gap_away
#print axioms EAS.Mild.gap_majorant

