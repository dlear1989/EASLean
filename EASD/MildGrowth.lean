import EASD.MildHighRates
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



theorem integral_growth {K : ℝ} (hK : 0 ≤ K) {f : ℝ → ℝ} (hc : Continuous f)
    (h : ∀ t ∈ Icc 0 T, f t ≤ f 0 + ∫ s in (0:ℝ)..t, K*f s) :
    ∀ t ∈ Icc 0 T, f t ≤ f 0 * Real.exp (K*t) := by
  let g := fun t => K*f t
  let Y := fun t => f 0 + ∫ s in (0:ℝ)..t, g s
  have hg : Continuous g := continuous_const.mul hc
  have hd (t : ℝ) : HasDerivAt Y (g t) t :=
    (intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
      (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt).const_add _
  have hy : Continuous Y := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have hgr : ∀ t ∈ Icc 0 T, Y t ≤ gronwallBound (f 0) K 0 (t-0) := by
    apply le_gronwallBound_of_liminf_deriv_right_le (f' := g) hy.continuousOn
    · intro t _ r hr
      exact (hd t).hasDerivWithinAt.liminf_right_slope_le hr
    · simp [Y]
    · intro t ht
      rw [add_zero]
      exact mul_le_mul_of_nonneg_left (h t (Ico_subset_Icc_self ht)) hK
  intro t ht
  simpa only [gronwallBound_ε0,sub_zero] using (h t ht).trans (hgr t ht)

theorem two_rates {K : ℝ} (hK : 0 ≤ K) {f g p q : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (hp : ContinuousOn p (Icc 0 T)) (hq : ContinuousOn q (Icc 0 T))
    (h1 : ∀ t ∈ Icc 0 T, f t ≤ f 0 + ∫ s in (0:ℝ)..t, p s)
    (h2 : ∀ t ∈ Icc 0 T, g t ≤ g 0 + ∫ s in (0:ℝ)..t, q s)
    (hb : ∀ t ∈ Icc 0 T, p t + q t ≤ K*(1 + f t + g t)) :
    ∀ t ∈ Icc 0 T, 1 + f t + g t ≤ (1 + f 0 + g 0)*Real.exp (K*t) := by
  have hc : Continuous (fun t => 1 + f t + g t) := (continuous_const.add hf).add hg
  apply integral_growth hK hc
  intro t ht
  have hm : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hi : IntervalIntegrable p volume 0 t := (hp.mono hm).intervalIntegrable_of_Icc ht.1
  have hj : IntervalIntegrable q volume 0 t := (hq.mono hm).intervalIntegrable_of_Icc ht.1
  have hh := intervalIntegral.integral_mono_on ht.1 (hi.add hj)
    ((continuous_const.mul hc).intervalIntegrable 0 t) (fun x hx => hb x (hm hx))
  rw [intervalIntegral.integral_add hi hj] at hh
  simp only [Pi.mul_apply] at hh
  linarith only [h1 t ht,h2 t ht,hh]

end
end EAS.Mild
#print axioms EAS.Mild.integral_growth
#print axioms EAS.Mild.two_rates