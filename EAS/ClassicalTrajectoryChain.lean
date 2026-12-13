import EAS.ClassicalInterval
import Mathlib.Analysis.Calculus.FDeriv.Partial

namespace EAS.ClassicalTrajectoryChain

open MeasureTheory Set Metric Filter
open scoped NNReal Topology

/-- The space-time chain rule from the actual classical partial
 derivatives. This supplies the ODE on characteristics for both
 density transport and the reflected velocity equation. -/
theorem derivative_on_curve {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T s : ℝ} (f : ℝ → OriginSpace d → F)
    (q : ℝ × OriginSpace d → F)
    (D : ℝ × OriginSpace d → (OriginSpace d →L[ℝ] F))
    (hdt : ∀ t ∈ Ioo 0 T, ∀ x, HasDerivAt (fun r => f r x) (q (t, x)) t)
    (hDx : ∀ t ∈ Ioo 0 T, ∀ x, HasFDerivAt (f t) (D (t, x)) x)
    (hqc : ContinuousOn q ((Ioo 0 T) ×ˢ (univ : Set (OriginSpace d))))
    (hDc : ContinuousOn D ((Ioo 0 T) ×ˢ (univ : Set (OriginSpace d))))
    (γ : ℝ → OriginSpace d) (v : OriginSpace d) (hs : s ∈ Ioo 0 T)
    (hγ : HasDerivAt γ v s) :
    HasDerivAt (fun t => f t (γ t)) (q (s, γ s) + D (s, γ s) v) s := by
  let D1 : ℝ → OriginSpace d → (ℝ →L[ℝ] F) := fun t x =>
    (1 : ℝ →L[ℝ] ℝ).smulRight (q (t, x))
  let D2 : ℝ → OriginSpace d → (OriginSpace d →L[ℝ] F) := fun t x => D (t, x)
  have hN : ((Ioo (0 : ℝ) T) ×ˢ (univ : Set (OriginSpace d))) ∈ 𝓝 (s, γ s) :=
    (isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hs, mem_univ _⟩
  have hd1 : ∀ᶠ p in 𝓝 (s, γ s), HasFDerivAt (fun t => f t p.2) (D1 p.1 p.2) p.1 := by
    filter_upwards [hN] with p hp
    exact (hdt p.1 hp.1 p.2).hasFDerivAt
  have hd2 : ∀ᶠ p in 𝓝 (s, γ s), HasFDerivAt (f p.1) (D2 p.1 p.2) p.2 := by
    filter_upwards [hN] with p hp
    exact hDx p.1 hp.1 p.2
  have hc1 : ContinuousAt (fun p : ℝ × OriginSpace d => D1 p.1 p.2) (s, γ s) :=
    ((ContinuousLinearMap.smulRightL ℝ ℝ F) (1 : ℝ →L[ℝ] ℝ)).continuous.continuousAt.comp
      (hqc.continuousAt hN)
  have hc2 : ContinuousAt (fun p : ℝ × OriginSpace d => D2 p.1 p.2) (s, γ s) :=
    hDc.continuousAt hN
  have hj := hasStrictFDerivAt_uncurry_coprod (f := f) (f₁ := D1) (f₂ := D2) (u := (s, γ s)) hd1 hd2 hc1 hc2
  have hp := (hasDerivAt_id s).prodMk hγ
  have h := hj.hasFDerivAt.comp_hasDerivAt s hp
  convert h using 1
  · ext t
    rfl
  · change q (s, γ s) + D (s, γ s) v = (1 : ℝ) • q (s, γ s) + D (s, γ s) v
    simp only [one_smul]

end EAS.ClassicalTrajectoryChain

#print axioms EAS.ClassicalTrajectoryChain.derivative_on_curve
