import EASD.ViscousForceDifference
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

variable {V M d R : ℝ} {u v : Pt n → Pt n} {f g : Pt n → ℝ}
open Metric

include hs hd in
theorem force_estimate (x : Pt n) (hR : 0 < R) (hx : ‖x‖+1 ≤ 2*R)
    (hu : ∀ z, ‖u z‖ ≤ V) (hv : ∀ z, ‖v z‖ ≤ V)
    (cu : Continuous u) (cv : Continuous v)
    (hf : Integrable f) (hg : Integrable g)
    (hM : ∀ z, |f z| ≤ M) (hG : ∀ z, |g z| ≤ M) (h : 0 ≤ d)
    (hρ : ∀ y, ‖y‖ ≤ 2*R → |f y - g y| ≤ d)
    (hb : ∀ y, ‖y‖ ≤ 2*R → ‖u y - v y‖ ≤ d) :
    ‖physicalAlignment σ f u x - physicalAlignment σ g v x‖ ≤
      (2*V) * (d * (∫ z : Pt n, nearKernel σ z) + ∫ y, |f y - g y|) +
      (M*(d+d) * (∫ z : Pt n, nearKernel σ z) +
        ((d+d) * (∫ y, |f y|) + (2*V)*tailMass R f)) := by
  have hV := (norm_nonneg _).trans (hv x)
  have hk := (nearKernel_integrable hd).comp_sub_left x
  have h1 := ((hk.const_mul d).add (hf.sub hg).abs).const_mul (2*V)
  have h2 := hk.const_mul (M*(d+d))
  have h3 := hf.abs.const_mul (d+d)
  have h4 := (tail_integrable R hf).const_mul (2*V)
  unfold physicalAlignment
  rw [← integral_sub (alignment_zero hs hd hf hM cu hu x).1
    (alignment_zero hs hd hg hG cv hv x).1]
  apply (norm_integral_le_of_norm_le (h1.add (h2.add (h3.add h4))) ?_).trans
  · rw [integral_add' h1 (h2.add (h3.add h4)),integral_add' h2 (h3.add h4),integral_add' h3 h4]
    simp only [integral_const_mul,integral_sub_left_eq_self,tailMass]
    rw [integral_add' (hk.const_mul d) (hf.sub hg).abs]
    simp only [Pi.sub_apply,integral_const_mul,integral_sub_left_eq_self,le_refl]
  refine Eventually.of_forall fun y => ?_
  have hy (hy : ‖x-y‖ < 1) : ‖y‖ ≤ 2*R := by
    linarith [show ‖y‖ ≤ ‖x‖+‖x-y‖ by simpa only [sub_sub_cancel] using norm_sub_le x (x-y)]
  have he : ‖u y-v y‖ ≤ d + 2*V*(1-radialCutoff R y) := by
    by_cases hh : ‖y‖ ≤ 2*R
    · exact (hb y hh).trans (le_add_of_nonneg_right
        (mul_nonneg (by positivity) (sub_nonneg.mpr (radialCutoff_le_one _ _))))
    rw [radialCutoff_eq_zero_of_le_norm hR (le_of_not_ge hh)]
    linarith [norm_sub_le (u y) (v y),hu y,hv y]
  apply (force_difference hs.le x y hu hv hM h (fun h => hρ y (hy h))
    (hb x (by linarith)) (fun h => hb y (hy h)) _ he).trans
  simp only [Pi.add_apply,Pi.sub_apply]
  exact le_of_eq (by ring)

end
end EAS.Mild
#print axioms EAS.Mild.force_estimate

