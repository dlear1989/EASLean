import EASD.HighSum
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

variable (μ : Mollifier n)
include hk hs hd μ
theorem quad_growth :
  ∀ B : ℝ, 0 ≤ B → ∃ K : ℝ, 0 ≤ K ∧
    ∀ {Y : StateSpace n (k+1)}, NonnegativeData Y →
    ∀ {d : TimedFamily hk hs hd μ Y} {q : LocalExtraction d} (v : BoundedLimit q),
    ∀ z : Icc (0:ℝ) d.T, (∀ a : Icc (0:ℝ) d.T, a ≤ z → coefficientSize hk (v.W a) ≤ B) →
      quad (v.W z) ≤ quad Y * Real.exp (K*z.val) := by
  intro B hB
  obtain ⟨C,hC,h⟩ := quad_integral hk hs hd μ hB
  refine ⟨3*C,by positivity,?_⟩
  intro Y hp d q v z hz
  have he (i : Icc (0:ℝ) d.T) : v.state i = v.W i := by
    unfold BoundedLimit.state
    rw [projIcc_val]
  have hi : v.state 0 = Y := (he d.zeroTime).trans (v.initial hp)
  let r := fun t => C * highSize (v.state t)^2
  have hr : Continuous r := continuous_const.mul ((v.high_cont hp).pow 2)
  have hg := accum_gronwall (f:=fun s => quad (v.state s)) (g:=fun _ => 3*C)
    continuous_const hr (fun _ => by positivity) (T:=z.val) (t:=z.val)
  have ha (t) (ht : t ∈ Icc (0:ℝ) z.val) : quad (v.state t) ≤ quad (v.state 0) + accum r t := by
    unfold r accum
    rw [intervalIntegral.integral_const_mul]
    apply h v hp t ⟨ht.1,ht.2.trans z.property.2⟩
    intro s j
    let i : Icc (0:ℝ) d.T := ⟨s,j.1.le,j.2.le.trans (ht.2.trans z.property.2)⟩
    exact (congrArg (coefficientSize hk) (he i)).le.trans (hz i (j.2.le.trans ht.2))
  have hb (t) (_ : t ∈ Icc (0:ℝ) z.val) : r t ≤ 3*C*quad (v.state t) :=
    (mul_le_mul_of_nonneg_left (high_sq_le_quad _) hC).trans (le_of_eq (by ring))
  have H := hg ha hb (right_mem_Icc.mpr z.property.1)
  rw [he z,hi] at H
  simpa [accum,mul_comm,mul_left_comm,mul_assoc] using H

end
end EAS.Mild
#print axioms EAS.Mild.quad_growth

