import EAS.SpatialTaylorRemainder
import Mathlib.Analysis.ODE.Gronwall

namespace EAS.FlowFrechetCriterion

open Set Filter
open scoped NNReal Topology

/-- The variational equation identifies the genuine derivative of a flow.
The quadratic Taylor remainder and Gronwall give an error O(|b-a|^2),
without interchanging spatial and temporal derivatives. -/
theorem hasFDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} {K H L : ℝ≥0}
    (u : ℝ → E → E) (Du : ℝ → E → E →L[ℝ] E) (X : ℝ → E → E)
    (hX0 : ∀ a, X 0 a = a)
    (hXc : ∀ a, ContinuousOn (fun s => X s a) (Icc 0 T))
    (hXd : ∀ a s, s ∈ Icc 0 T → HasDerivWithinAt (fun r => X r a)
      (u s (X s a)) (Icc 0 T) s)
    (hXLip : ∀ s ∈ Icc 0 T, LipschitzWith L (X s))
    (huD : ∀ s ∈ Icc 0 T, ∀ x, HasFDerivAt (u s) (Du s x) x)
    (hK : ∀ s ∈ Icc 0 T, ∀ x, ‖Du s x‖ ≤ (K : ℝ))
    (hH : ∀ s ∈ Icc 0 T, LipschitzWith H (Du s))
    (a : E) (J : ℝ → E →L[ℝ] E)
    (hJ0 : J 0 = ContinuousLinearMap.id ℝ E) (hJc : ContinuousOn J (Icc 0 T))
    (hJd : ∀ s ∈ Icc 0 T, HasDerivWithinAt J ((Du s (X s a)).comp (J s)) (Icc 0 T) s)
    {t : ℝ} (ht : t ∈ Icc 0 T) : HasFDerivAt (X t) (J t) a := by
  let C : ℝ := (H : ℝ) * (L : ℝ)^2
  let R (b : E) (s : ℝ) : E := X s b - X s a - J s (b - a)
  let V (b : E) (s : ℝ) : E := u s (X s b) - u s (X s a) - Du s (X s a) (J s (b - a))
  have hRc (b : E) : ContinuousOn (R b) (Icc 0 T) :=
    ((hXc b).sub (hXc a)).sub (hJc.clm_apply continuousOn_const)
  have hRd (b : E) (s : ℝ) (hs : s ∈ Icc 0 T) :
      HasDerivWithinAt (R b) (V b s) (Icc 0 T) s := by
    have he := (ContinuousLinearMap.apply ℝ E (b - a)).hasFDerivAt.comp_hasDerivWithinAt s (hJd s hs)
    exact ((hXd b s hs).sub (hXd a s hs)).sub he
  have hR0 (b : E) : R b 0 = 0 := by
    simp only [R, hX0, hJ0, ContinuousLinearMap.id_apply, sub_self]
  have hV (b : E) (s : ℝ) (hs : s ∈ Icc 0 T) :
      ‖V b s‖ ≤ (K : ℝ) * ‖R b s‖ + C * ‖b - a‖^2 := by
    have hTaylor := EAS.SpatialTaylorRemainder.quadratic (u s) (Du s) (huD s hs) (hH s hs) (X s a) (X s b)
    have hδ : ‖X s b - X s a‖ ≤ (L : ℝ) * ‖b - a‖ := by
      simpa only [dist_eq_norm] using (hXLip s hs).dist_le_mul b a
    have heq : V b s = Du s (X s a) (R b s) +
        (u s (X s b) - u s (X s a) - Du s (X s a) (X s b - X s a)) := by
      simp only [V, R, map_sub]
      abel
    rw [heq]
    apply (norm_add_le _ _).trans
    apply add_le_add
    · exact ((Du s (X s a)).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hK s hs _) (norm_nonneg _))
    · calc
        _ ≤ (H : ℝ) * ‖X s b - X s a‖ ^ 2 := hTaylor
        _ ≤ (H : ℝ) * ((L : ℝ) * ‖b - a‖)^2 := by gcongr
        _ = _ := by dsimp only [C]; ring
  have hRbound (b : E) : ‖R b t‖ ≤ gronwallBound 0 (K : ℝ) C t * ‖b - a‖^2 := by
    have hr (s : ℝ) (hs : s ∈ Ico 0 T) : HasDerivWithinAt (R b) (V b s) (Ici s) s := by
      apply (hRd b s ⟨hs.1, hs.2.le⟩).mono_of_mem_nhdsWithin
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hs.2)] with r hr hrt
      exact ⟨hs.1.trans hr, hrt.le⟩
    have he := norm_le_gronwallBound_of_norm_deriv_right_le (hRc b) hr
      (by rw [hR0, norm_zero]) (fun s hs => hV b s ⟨hs.1, hs.2.le⟩) t ht
    rw [sub_zero] at he
    convert he using 1
    unfold gronwallBound
    split_ifs <;> ring
  let D : ℝ := |gronwallBound 0 (K : ℝ) C t|
  have hb (b : E) : ‖b - a‖⁻¹ * ‖X t b - X t a - J t (b - a)‖ ≤ D * ‖b - a‖ := by
    have hh : ‖R b t‖ ≤ D * ‖b - a‖^2 := (hRbound b).trans
      (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _))
    change ‖b - a‖⁻¹ * ‖R b t‖ ≤ _
    by_cases hz : ‖b - a‖ = 0
    · simp only [hz, inv_zero, zero_mul, mul_zero, le_rfl]
    · calc
        _ ≤ ‖b - a‖⁻¹ * (D * ‖b - a‖^2) := mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr (norm_nonneg _))
        _ = _ := by field_simp
  rw [hasFDerivAt_iff_tendsto]
  apply squeeze_zero (fun b => mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _)) hb
  have he : Tendsto (fun b : E => D * ‖b - a‖) (𝓝 a) (𝓝 (D * ‖a - a‖)) :=
    ((continuous_id.sub (continuous_const (y := a))).norm.continuousAt (x := a)).tendsto.const_mul D
  simpa only [sub_self, norm_zero, mul_zero] using he

end EAS.FlowFrechetCriterion

#print axioms EAS.FlowFrechetCriterion.hasFDerivAt
