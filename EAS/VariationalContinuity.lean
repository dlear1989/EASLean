import EAS.CompactClassicalBounds
import Mathlib.Analysis.ODE.Gronwall

namespace EAS.VariationalContinuity

open Set Filter
open scoped NNReal Topology

/-- Continuous dependence of the matrix variational solution on its
parameter. A compact-time bound is needed only for the fixed base curve. -/
theorem continuous {P E : Type*} [PseudoMetricSpace P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {T : ℝ} {K H : ℝ≥0}
    (D : ℝ → P → E →L[ℝ] E) (J : P → ℝ → E →L[ℝ] E)
    (hK : ∀ s ∈ Icc 0 T, ∀ a, ‖D s a‖ ≤ (K : ℝ))
    (hH : ∀ s ∈ Icc 0 T, LipschitzWith H (D s))
    (hJ0 : ∀ a, J a 0 = ContinuousLinearMap.id ℝ E)
    (hJc : ∀ a, ContinuousOn (J a) (Icc 0 T))
    (hJd : ∀ a s, s ∈ Icc 0 T → HasDerivWithinAt (J a) ((D s a).comp (J a s)) (Icc 0 T) s)
    {t : ℝ} (ht : t ∈ Icc 0 T) : Continuous (fun a => J a t) := by
  apply continuous_iff_continuousAt.mpr
  intro a
  obtain ⟨M, hM⟩ := EAS.CompactClassicalBounds.exists_uniform_norm_bound (J a) (hJc a)
  let C : ℝ := (H : ℝ) * (M : ℝ)
  have hb (b : P) : ‖J b t - J a t‖ ≤ gronwallBound 0 (K : ℝ) C t * dist b a := by
    let R : ℝ → E →L[ℝ] E := fun s => J b s - J a s
    let V : ℝ → E →L[ℝ] E := fun s => (D s b).comp (J b s) - (D s a).comp (J a s)
    have hr (s : ℝ) (hs : s ∈ Ico 0 T) : HasDerivWithinAt R (V s) (Ici s) s := by
      apply ((hJd b s ⟨hs.1, hs.2.le⟩).sub (hJd a s ⟨hs.1, hs.2.le⟩)).mono_of_mem_nhdsWithin
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hs.2)] with r hr hrt
      exact ⟨hs.1.trans hr, hrt.le⟩
    have hbound (s : ℝ) (hs : s ∈ Ico 0 T) : ‖V s‖ ≤ (K : ℝ) * ‖R s‖ + C * dist b a := by
      have heq : V s = (D s b).comp (R s) + (D s b - D s a).comp (J a s) := by
        ext x
        simp only [V, R, ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
          ContinuousLinearMap.comp_apply, map_sub]
        abel
      rw [heq]
      apply (norm_add_le _ _).trans
      apply add_le_add
      · exact ((D s b).opNorm_comp_le _).trans
          (mul_le_mul_of_nonneg_right (hK s ⟨hs.1, hs.2.le⟩ b) (norm_nonneg _))
      · calc
          _ ≤ ‖D s b - D s a‖ * ‖J a s‖ := ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ ((H : ℝ) * dist b a) * (M : ℝ) := mul_le_mul
            (by simpa only [dist_eq_norm] using (hH s ⟨hs.1, hs.2.le⟩).dist_le_mul b a)
            (hM s ⟨hs.1, hs.2.le⟩) (norm_nonneg _) (mul_nonneg H.coe_nonneg dist_nonneg)
          _ = _ := by dsimp only [C]; ring
    have he := norm_le_gronwallBound_of_norm_deriv_right_le (f := R) (f' := V) (δ := 0) (K := (K : ℝ))
      (ε := C * dist b a) ((hJc b).sub (hJc a)) hr
      (by simp only [R, hJ0, sub_self, norm_zero, le_rfl]) hbound t ht
    rw [sub_zero] at he
    convert he using 1
    unfold gronwallBound
    split_ifs <;> ring
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero (fun b => norm_nonneg _) (fun b => (hb b).trans
    (mul_le_mul_of_nonneg_right (le_abs_self _) dist_nonneg))
  have he : Tendsto (fun b : P => |gronwallBound 0 (K : ℝ) C t| * dist b a)
      (𝓝 a) (𝓝 (|gronwallBound 0 (K : ℝ) C t| * dist a a)) :=
    (continuous_id.dist (continuous_const (y := a))).continuousAt.tendsto.const_mul _
  simpa only [dist_self, mul_zero] using he

end EAS.VariationalContinuity

#print axioms EAS.VariationalContinuity.continuous
