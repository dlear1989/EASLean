import EASD.LifeHBound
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

theorem accum_gronwall {f g r : ℝ → ℝ} (hg : Continuous g) (hr : Continuous r)
    (hp : ∀ t, 0 ≤ g t)
    (h : ∀ t ∈ Icc (0:ℝ) T, f t ≤ f 0 + accum r t)
    (hb : ∀ t ∈ Icc (0:ℝ) T, r t ≤ g t * f t) (j : t ∈ Icc (0:ℝ) T) :
    f t ≤ f 0 * Real.exp (accum g t) := by
  let Y := fun s => f 0 + accum r s
  let W := fun s => Real.exp (-accum g s)
  have he (s) : HasDerivAt (fun z => W z * Y z)
      (W s * (-g s) * Y s + W s * r s) s :=
    ((accum_dt hg s).neg.exp).mul ((accum_dt hr s).const_add _)
  have hc : Continuous (fun z => W z * Y z) :=
    continuous_iff_continuousAt.mpr fun s => (he s).continuousAt
  have ha : AntitoneOn (fun z => W z * Y z) (Icc 0 T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) hc.continuousOn
      (fun s _ => (he s).differentiableAt.differentiableWithinAt) ?_
    intro s hs
    have hj := interior_subset hs
    have hl : r s ≤ g s * Y s := (hb s hj).trans (mul_le_mul_of_nonneg_left (h s hj) (hp s))
    rw [(he s).deriv]
    linarith only [mul_le_mul_of_nonneg_left hl (show 0 ≤ W s from (Real.exp_pos _).le)]
  have he' : Real.exp (-accum g t) * Y t ≤ f 0 := by
    simpa [W,Y,accum] using ha (left_mem_Icc.mpr (j.1.trans j.2)) j j.1
  rw [Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _),mul_comm] at he'
  exact (h t j).trans he'

end
end EAS.Mild
#print axioms EAS.Mild.accum_gronwall

