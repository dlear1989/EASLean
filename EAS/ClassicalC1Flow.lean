import EAS.ClassicalDifferentiableFlow
import EAS.VariationalContinuity
import EAS.VariationalInvertibility

namespace EAS.ClassicalC1Flow

open MeasureTheory Set
open scoped NNReal Topology BoundedContinuousFunction

/-- The actual classical flow consists of C1 diffeomorphisms: the forward
maps and their inverses are continuously Frechet differentiable. Spatial
continuity of the derivative and invertibility are derived from the
variational equation, not assumed as extra flow hypotheses. -/
theorem exists_flow {d : ℕ} {T σ : ℝ} {hT : 0 ≤ T}
    (sol : EAS.ClassicalInterval.Solution d T hT σ) :
    ∃ X : ℝ → OriginSpace d → OriginSpace d,
      (∀ a, X 0 a = a) ∧
      (∀ a, ContinuousOn (fun s => X s a) (Icc 0 T)) ∧
      (∀ a s, s ∈ Icc 0 T → HasDerivWithinAt (fun r => X r a)
        (EAS.ClassicalDensityCharacteristics.velocity sol s (X s a)) (Icc 0 T) s) ∧
      (∀ t ∈ Icc 0 T, Continuous (fderiv ℝ (X t))) ∧
      (∀ t ∈ Icc 0 T, ∃ e : OriginSpace d ≃ₜ OriginSpace d,
        (∀ a, e a = X t a) ∧ ContDiff ℝ 1 (e : OriginSpace d → OriginSpace d) ∧
          ContDiff ℝ 1 (e.symm : OriginSpace d → OriginSpace d)) := by
  obtain ⟨X, J, hX0, hXc, hXd, hFD, hJ0, hJc, hJd, hbij⟩ :=
    EAS.ClassicalDifferentiableFlow.exists_flow sol
  let u := EAS.ClassicalDensityCharacteristics.velocity sol
  let Du := EAS.ClassicalInterval.extend hT sol.fields.velocityDeriv
  have hDuc := EAS.ClassicalInterval.extend_continuous hT sol.fields.velocityDeriv_continuous
  have hDDuc := EAS.ClassicalInterval.extend_continuous hT sol.fields.velocitySecond_continuous
  obtain ⟨K, hK⟩ := EAS.CompactClassicalBounds.exists_uniform_norm_bound Du hDuc.continuousOn
  obtain ⟨H, hH⟩ := EAS.CompactClassicalBounds.exists_uniform_norm_bound
    (EAS.ClassicalInterval.extend hT sol.fields.velocitySecond) hDDuc.continuousOn
  have hDu (s : ℝ) (hs : s ∈ Icc 0 T) (x : OriginSpace d) : ‖Du s x‖ ≤ (K : ℝ) :=
    ((Du s).norm_coe_le_norm x).trans (hK s hs)
  have huLip (s : ℝ) (hs : s ∈ Icc 0 T) : LipschitzWith K (u s) :=
    EAS.ClassicalSpatialBounds.lipschitz_of_derivative_bound _ (Du s)
      (sol.fields.velocity_hasFDerivAt (projIcc 0 T hT s)) (hDu s hs)
  have hDuLip (s : ℝ) (hs : s ∈ Icc 0 T) : LipschitzWith H (Du s) :=
    EAS.ClassicalSpatialBounds.lipschitz_of_derivative_bound (Du s)
      (fun x => EAS.ClassicalInterval.extend hT sol.fields.velocitySecond s x)
      (sol.fields.velocityDeriv_hasFDerivAt (projIcc 0 T hT s))
      (fun x => ((EAS.ClassicalInterval.extend hT sol.fields.velocitySecond s).norm_coe_le_norm x).trans (hH s hs))
  have he (t : ℝ) (ht : t ∈ Icc 0 T) := EAS.BoundedFlowHomeomorph.homeomorph
    (fun s => u s) huLip X hX0 hXc hXd (fun s hs => (hbij s hs).2) ht
  let L : ℝ≥0 := Real.toNNReal (Real.exp ((K : ℝ)*T))
  have hXLip (s : ℝ) (hs : s ∈ Icc 0 T) : LipschitzWith L (X s) := by
    obtain ⟨e, heq, hf, _⟩ := he s hs
    have hl : Real.toNNReal (Real.exp ((K : ℝ)*s)) ≤ L :=
      Real.toNNReal_mono (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 K.coe_nonneg))
    have heq' : (fun a => e a) = X s := funext heq
    simpa only [heq'] using hf.weaken hl
  have hJsp (t : ℝ) (ht : t ∈ Icc 0 T) : Continuous (fun a => J a t) :=
    EAS.VariationalContinuity.continuous (K := K) (H := H*L)
      (fun s a => Du s (X s a)) J
      (fun s hs a => hDu s hs _) (fun s hs => (hDuLip s hs).comp (hXLip s hs)) hJ0 hJc hJd ht
  have hC1 (t : ℝ) (ht : t ∈ Icc 0 T) : ContDiff ℝ 1 (X t) :=
    contDiff_one_iff_hasFDerivAt.mpr ⟨(fun a => J a t), hJsp t ht, (fun a => hFD a t ht)⟩
  refine ⟨X, hX0, hXc, hXd, ?_, ?_⟩
  · intro t ht
    have heq : fderiv ℝ (X t) = fun a => J a t := funext (fun a => (hFD a t ht).fderiv)
    rw [heq]
    exact hJsp t ht
  · intro t ht
    obtain ⟨e, heq, _, _⟩ := he t ht
    have heq' : (e : OriginSpace d → OriginSpace d) = X t := funext heq
    have hforward : ContDiff ℝ 1 (e : OriginSpace d → OriginSpace d) := by rw [heq']; exact hC1 t ht
    let F (a : OriginSpace d) : OriginSpace d ≃L[ℝ] OriginSpace d :=
      (LinearEquiv.ofInjectiveEndo (J a t).toLinearMap
        (EAS.VariationalInvertibility.injective (K := K) (fun s => Du s (X s a)) (J a)
          (fun s hs => hDu s hs _) (hJ0 a) (hJc a) (hJd a) ht)).toContinuousLinearEquiv
    have hF (a : OriginSpace d) : HasFDerivAt e (F a : OriginSpace d →L[ℝ] OriginSpace d) a := by
      change HasFDerivAt e (J a t) a
      rw [heq']
      exact hFD a t ht
    exact ⟨e, heq, hforward, e.contDiff_symm hF hforward⟩

end EAS.ClassicalC1Flow

#print axioms EAS.ClassicalC1Flow.exists_flow
