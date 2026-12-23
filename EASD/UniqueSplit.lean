import EASD.UniqueDerivative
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

variable [NeZero n] {σ M N U V : ℝ} {A B : ℝ≥0}
    {ρ r : Pt n → ℝ} {u v : Pt n → Pt n}

theorem alignment_split (hs : 0 < σ) (hd : σ < n)
    (hi : Integrable ρ) (hj : Integrable r)
    (hr : ∀ y, |ρ y| ≤ M) (hq : ∀ y, |r y| ≤ N)
    (ha : Continuous u) (hb : Continuous v)
    (hu : ∀ y, ‖u y‖ ≤ U) (hv : ∀ y, ‖v y‖ ≤ V) (x : Pt n) :
    physicalAlignment σ ρ u x - physicalAlignment σ r v x =
      physicalAlignment σ (ρ-r) u x + physicalAlignment σ r (u-v) x := by
  have hp (y) : |(ρ-r) y| ≤ M+N :=
    (abs_sub _ _).trans (add_le_add (hr y) (hq y))
  have hw (y) : ‖(u-v) y‖ ≤ U+V :=
    (norm_sub_le _ _).trans (add_le_add (hu y) (hv y))
  unfold physicalAlignment
  rw [← integral_sub (alignment_zero hs hd hi hr ha hu x).1
      (alignment_zero hs hd hj hq hb hv x).1,
    ← integral_add (alignment_zero hs hd (hi.sub hj) hp ha hu x).1
      (alignment_zero hs hd hj hq (ha.sub hb) hw x).1]
  apply integral_congr_ae
  filter_upwards with y
  simp only [alignmentIntegrand,Pi.sub_apply]
  module

end
end EAS.Mild
#print axioms EAS.Mild.alignment_split

