import EAS.OriginCutoffLimit
import EAS.OriginTransport

namespace EAS.OriginVelocity

open Set Filter MeasureTheory Metric
open scoped Topology

/-- Differentiate the time-integrated velocity equation in space, then
use the FTC in time. This avoids assuming commutation of mixed derivatives.
F is the first component of alignment minus convection on the first axis;
q is its spatial derivative at zero. The analytic alignment-gradient lemma
must supply the uniform local Lipschitz bound and the spatial derivative. -/
theorem derivative_from_integrated_velocity
    {T r L : ℝ} (hT : 0 ≤ T) (hr : 0 < r)
    (V : ℝ → ℝ → ℝ) (a q : ℝ → ℝ) (F : ℝ → ℝ → ℝ)
    (hV : ∀ t ∈ Icc 0 T, HasDerivAt (V t) (a t) 0)
    (hq : ContinuousOn q (Icc 0 T))
    (hF : ∀ x ∈ ball (0 : ℝ) r, ContinuousOn (F x) (Icc 0 T))
    (hLip : ∀ s ∈ Icc 0 T,
      LipschitzOnWith (Real.nnabs L) (fun x => F x s) (ball 0 r))
    (hD : ∀ s ∈ Icc 0 T, HasDerivAt (fun x => F x s) (q s) 0)
    (hPDE : ∀ t ∈ Icc 0 T, ∀ᶠ x in 𝓝 (0 : ℝ),
      V t x - V 0 x = ∫ s in (0 : ℝ)..t, F x s) :
    ContinuousOn a (Icc 0 T) ∧
      ∀ t ∈ Ioo 0 T, HasDerivAt a (q t) t := by
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have hbound0 : (0 : ℝ) ∈ ball (0 : ℝ) r := by simpa using hr
  have hint (t : ℝ) (ht : t ∈ Icc 0 T) :
      a t - a 0 = ∫ s in (0 : ℝ)..t, q s := by
    have hsub : uIcc (0 : ℝ) t ⊆ Icc 0 T := by
      rw [uIcc_of_le ht.1]
      exact fun _ hs => ⟨hs.1, hs.2.trans ht.2⟩
    have hFI (x : ℝ) (hx : x ∈ ball (0 : ℝ) r) :
        IntervalIntegrable (F x) volume 0 t :=
      ((hF x hx).mono hsub).intervalIntegrable
    have hqI : IntervalIntegrable q volume 0 t :=
      (hq.mono hsub).intervalIntegrable
    have hmem (s : ℝ) (hs : s ∈ uIoc (0 : ℝ) t) : s ∈ Icc 0 T := by
      rw [uIoc_of_le ht.1] at hs
      exact ⟨hs.1.le, hs.2.trans ht.2⟩
    have hmeas : ∀ᶠ x in 𝓝 (0 : ℝ),
        AEStronglyMeasurable (F x) (volume.restrict (uIoc 0 t)) := by
      filter_upwards [ball_mem_nhds (0 : ℝ) hr] with x hx
      exact (intervalIntegrable_iff.mp (hFI x hx)).aestronglyMeasurable
    have hder := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_lip
      (μ := volume) (a := 0) (b := t) (x₀ := (0 : ℝ))
      (F := F) (F' := q) (bound := fun _ => L)
      (ball_mem_nhds (0 : ℝ) hr) hmeas (hFI 0 hbound0)
      (intervalIntegrable_iff.mp hqI).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun s hs => hLip s (hmem s hs)))
      (intervalIntegrable_const)
      (Filter.Eventually.of_forall (fun s hs => hD s (hmem s hs)))
    have hdV : HasDerivAt (fun x => V t x - V 0 x) (a t - a 0) 0 :=
      (hV t ht).sub (hV 0 h0)
    have hdI : HasDerivAt (fun x => ∫ s in (0 : ℝ)..t, F x s) (a t - a 0) 0 :=
      hdV.congr_of_eventuallyEq (by
        filter_upwards [hPDE t ht] with x hx
        exact hx.symm)
    exact hdI.unique hder.2
  exact EAS.origin_regular_of_integrated_flux hT hq hint

/-- The spatial derivative of alignment minus convection on the first
axis has the source value in `eq:a-identity`. The transport derivative
is proved from the coordinate parities, not assumed equal to a². -/
theorem source_derivative_from_alignment_and_parity
    {d : ℕ} (U V : Fin (d + 1) → ℝ → ℝ)
    (dU dV : Fin (d + 1) → ℝ) (alignment : ℝ → ℝ) (σ b I₀ : ℝ)
    (hU : ∀ k, HasDerivAt (U k) (dU k) 0)
    (hV : ∀ k, HasDerivAt (V k) (dV k) 0)
    (hzero : ∀ k, U k 0 = 0)
    (heven : ∀ j : Fin d, ∀ x, U j.succ (-x) = U j.succ x)
    (hlong : V 0 0 = dU 0)
    (hA : HasDerivAt alignment (σ * I₀ - b * dU 0) 0) :
    HasDerivAt (fun x => alignment x - ∑ k, U k x * V k x)
      (-(dU 0)^2 - b * dU 0 + σ * I₀) 0 := by
  have h := hA.sub (EAS.OriginTransport.longitudinal_transport_at_origin
    U V dU dV hU hV hzero heven hlong)
  convert h using 1
  ring

end EAS.OriginVelocity

#print axioms EAS.OriginVelocity.derivative_from_integrated_velocity

#print axioms EAS.OriginVelocity.source_derivative_from_alignment_and_parity
