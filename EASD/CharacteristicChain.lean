import Mathlib.Analysis.Calculus.FDeriv.Partial
import EASD.CharacteristicFlow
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

-- Adapted from EASLean 892face, ClassicalTrajectoryChain and DensityFlow.
/-- The space-time chain rule from the actual classical partial
 derivatives. This supplies the ODE on characteristics for both
 density transport and the reflected velocity equation. -/
theorem derivative_on_curve {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T s : ℝ} (f : ℝ → Pt n → F)
    (q : ℝ × Pt n → F)
    (D : ℝ × Pt n → (Pt n →L[ℝ] F))
    (hdt : ∀ t ∈ Ioo 0 T, ∀ x, HasDerivAt (fun r => f r x) (q (t, x)) t)
    (hDx : ∀ t ∈ Ioo 0 T, ∀ x, HasFDerivAt (f t) (D (t, x)) x)
    (hqc : ContinuousOn q ((Ioo 0 T) ×ˢ (univ : Set (Pt n))))
    (hDc : ContinuousOn D ((Ioo 0 T) ×ˢ (univ : Set (Pt n))))
    (γ : ℝ → Pt n) (v : Pt n) (hs : s ∈ Ioo 0 T)
    (hγ : HasDerivAt γ v s) :
    HasDerivAt (fun t => f t (γ t)) (q (s, γ s) + D (s, γ s) v) s := by
  let D1 : ℝ → Pt n → (ℝ →L[ℝ] F) := fun t x =>
    (1 : ℝ →L[ℝ] ℝ).smulRight (q (t, x))
  let D2 : ℝ → Pt n → (Pt n →L[ℝ] F) := fun t x => D (t, x)
  have hN : ((Ioo (0 : ℝ) T) ×ˢ (univ : Set (Pt n))) ∈ 𝓝 (s, γ s) :=
    (isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hs, mem_univ _⟩
  have hd1 : ∀ᶠ p in 𝓝 (s, γ s), HasFDerivAt (fun t => f t p.2) (D1 p.1 p.2) p.1 := by
    filter_upwards [hN] with p hp
    exact (hdt p.1 hp.1 p.2).hasFDerivAt
  have hd2 : ∀ᶠ p in 𝓝 (s, γ s), HasFDerivAt (f p.1) (D2 p.1 p.2) p.2 := by
    filter_upwards [hN] with p hp
    exact hDx p.1 hp.1 p.2
  have hc1 : ContinuousAt (fun p : ℝ × Pt n => D1 p.1 p.2) (s, γ s) :=
    ((ContinuousLinearMap.smulRightL ℝ ℝ F) (1 : ℝ →L[ℝ] ℝ)).continuous.continuousAt.comp
      (hqc.continuousAt hN)
  have hc2 : ContinuousAt (fun p : ℝ × Pt n => D2 p.1 p.2) (s, γ s) :=
    hDc.continuousAt hN
  have hj := hasStrictFDerivAt_uncurry_coprod (f := f) (f₁ := D1) (f₂ := D2) (u := (s, γ s)) hd1 hd2 hc1 hc2
  have hp := (hasDerivAt_id s).prodMk hγ
  have h := hj.hasFDerivAt.comp_hasDerivAt s hp
  convert! h using 1
  · change q (s, γ s) + D (s, γ s) v = (1 : ℝ) • q (s, γ s) + D (s, γ s) v
    simp only [one_smul]

/-- A scalar quantity with zero derivative in the interior is conserved
even at the endpoints. This includes the degenerate interval T = 0. -/
private theorem conserved_on_interval {T : ℝ} {q : ℝ → ℝ}
    (hc : ContinuousOn q (Icc 0 T))
    (hd : ∀ s ∈ Ioo 0 T, HasDerivAt q 0 s)
    {t : ℝ} (ht : t ∈ Icc 0 T) : q t = q 0 := by
  have hdiff : DifferentiableOn ℝ q (interior (Icc 0 T)) := by
    rw [interior_Icc]
    exact fun s hs => (hd s hs).differentiableAt.differentiableWithinAt
  have hinc : MonotoneOn q (Icc 0 T) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 T) hc hdiff
    intro s hs
    rw [interior_Icc] at hs
    exact (hd s hs).deriv.ge
  have hdec : AntitoneOn q (Icc 0 T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hc hdiff
    intro s hs
    rw [interior_Icc] at hs
    exact (hd s hs).deriv.le
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
  exact le_antisymm (hdec h0 ht ht.1) (hinc h0 ht ht.1)

section
variable {T : ℝ} {r D : ℝ → ℝ}
variable (hr : ContinuousOn r (Icc 0 T))
variable (hD : ContinuousOn D (Icc 0 T))
variable (hODE : ∀ s ∈ Ioo 0 T, HasDerivAt r (-(D s) * r s) s)

include hr hD hODE in
/-- Density along one characteristic, with D the divergence along it. -/
theorem density_along_flow {t : ℝ} (ht : t ∈ Icc 0 T) :
    r t = r 0 * Real.exp (-(∫ s in (0 : ℝ)..t, D s)) := by
  have hT := ht.1.trans ht.2
  let p : ℝ → ℝ := fun x => max 0 (min x T)
  have hp : Continuous p := continuous_const.max (continuous_id.min continuous_const)
  have hmem (x : ℝ) : p x ∈ Icc 0 T :=
    ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩
  have hfix (x : ℝ) (hx : x ∈ Icc 0 T) : p x = x := by
    simp only [p, min_eq_left hx.2, max_eq_right hx.1]
  have hc : Continuous (fun x => D (p x)) :=
    hD.comp_continuous hp hmem
  let A : ℝ → ℝ := fun x => ∫ s in (0 : ℝ)..x, D (p s)
  have hA (x : ℝ) : HasDerivAt A (D (p x)) x :=
    (intervalIntegral.integral_hasStrictDerivAt_right
      (hc.intervalIntegrable 0 x) (hc.stronglyMeasurableAtFilter _ _)
      hc.continuousAt).hasDerivAt
  have hAc : Continuous A := continuous_iff_continuousAt.mpr
    (fun x => (hA x).continuousAt)
  let q : ℝ → ℝ := fun x => Real.exp (A x) * r x
  have hqc : ContinuousOn q (Icc 0 T) :=
    (Real.continuous_exp.comp hAc).continuousOn.mul hr
  have hqd (s : ℝ) (hs : s ∈ Ioo 0 T) : HasDerivAt q 0 s := by
    have hAs : HasDerivAt A (D s) s := by
      simpa only [hfix s ⟨hs.1.le, hs.2.le⟩] using hA s
    have hd := hAs.exp.mul (hODE s hs)
    rw [show Real.exp (A s) * D s * r s + Real.exp (A s) * (-D s * r s) = 0
      by ring] at hd
    exact hd
  have he := conserved_on_interval hqc hqd ht
  have hAt : A t = ∫ s in (0 : ℝ)..t, D s := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ht.1] at hs
    exact congrArg D (hfix s ⟨hs.1, hs.2.trans ht.2⟩)
  have hA0 : A 0 = 0 := by simp [A]
  change Real.exp (A t) * r t = Real.exp (A 0) * r 0 at he
  rw [hA0, Real.exp_zero, one_mul] at he
  rw [← hAt, Real.exp_neg, ← div_eq_mul_inv]
  exact (eq_div_iff (Real.exp_pos _).ne').mpr (by rw [mul_comm]; exact he)
end

end
end EAS.Mild
#print axioms EAS.Mild.derivative_on_curve
#print axioms EAS.Mild.density_along_flow

