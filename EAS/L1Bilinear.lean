import EAS.L1Continuous

namespace EAS.L1Bilinear

open MeasureTheory Filter
open scoped Topology BoundedContinuousFunction

variable {d : ℕ} {F G H : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Pairing an L1 field with a bounded continuous coefficient is integrable. -/
theorem integrable (B : F →L[ℝ] G →L[ℝ] H) (f : OriginSpace d → F)
    (g : OriginSpace d →ᵇ G) (hf : Integrable f) :
    Integrable (fun x => B (f x) (g x)) := by
  have hm := B.continuous₂.comp_aestronglyMeasurable
    (hf.aestronglyMeasurable.prodMk g.continuous.aestronglyMeasurable)
  apply (hf.norm.const_mul (‖B‖ * ‖g‖)).mono' hm
  filter_upwards with x
  calc
    _ ≤ ‖B‖ * ‖f x‖ * ‖g x‖ := B.le_opNorm₂ _ _
    _ ≤ ‖B‖ * ‖f x‖ * ‖g‖ :=
      mul_le_mul_of_nonneg_left (g.norm_coe_le_norm x) (by positivity)
    _ = _ := by ring

/-- Bilinear stability in L1 times the uniform norm. -/
theorem sub_bound (B : F →L[ℝ] G →L[ℝ] H)
    (f₁ f₀ : OriginSpace d → F) (g₁ g₀ : OriginSpace d →ᵇ G)
    (hf₁ : Integrable f₁) (hf₀ : Integrable f₀) :
    (∫ x, ‖B (f₁ x) (g₁ x) - B (f₀ x) (g₀ x)‖) ≤
      ‖B‖ * ‖g₁‖ * (∫ x, ‖f₁ x - f₀ x‖) +
      ‖B‖ * ‖g₁ - g₀‖ * ∫ x, ‖f₀ x‖ := by
  have hi₁ := integrable B f₁ g₁ hf₁
  have hi₀ := integrable B f₀ g₀ hf₀
  have hD := (hf₁.sub hf₀).norm
  have hbound (x : OriginSpace d) :
      ‖B (f₁ x) (g₁ x) - B (f₀ x) (g₀ x)‖ ≤
      (‖B‖ * ‖g₁‖) * ‖f₁ x - f₀ x‖ + (‖B‖ * ‖g₁ - g₀‖) * ‖f₀ x‖ := by
    have heq : B (f₁ x) (g₁ x) - B (f₀ x) (g₀ x) =
        B (f₁ x - f₀ x) (g₁ x) + B (f₀ x) ((g₁ - g₀) x) := by
      simp only [map_sub, ContinuousLinearMap.sub_apply, BoundedContinuousFunction.sub_apply]
      abel
    rw [heq]
    calc
      _ ≤ ‖B (f₁ x - f₀ x) (g₁ x)‖ + ‖B (f₀ x) ((g₁ - g₀) x)‖ := norm_add_le _ _
      _ ≤ ‖B‖ * ‖f₁ x - f₀ x‖ * ‖g₁ x‖ + ‖B‖ * ‖f₀ x‖ * ‖(g₁ - g₀) x‖ :=
        add_le_add (B.le_opNorm₂ _ _) (B.le_opNorm₂ _ _)
      _ ≤ ‖B‖ * ‖f₁ x - f₀ x‖ * ‖g₁‖ + ‖B‖ * ‖f₀ x‖ * ‖g₁ - g₀‖ := by
        exact add_le_add
          (mul_le_mul_of_nonneg_left (g₁.norm_coe_le_norm x) (by positivity))
          (mul_le_mul_of_nonneg_left ((g₁ - g₀).norm_coe_le_norm x) (by positivity))
      _ = _ := by ring
  calc
    _ ≤ ∫ x, (‖B‖ * ‖g₁‖) * ‖f₁ x - f₀ x‖ + (‖B‖ * ‖g₁ - g₀‖) * ‖f₀ x‖ :=
      integral_mono (hi₁.sub hi₀).norm ((hD.const_mul _).add (hf₀.norm.const_mul _)) hbound
    _ = _ := by
      have hsum := integral_add (hD.const_mul (‖B‖ * ‖g₁‖)) (hf₀.norm.const_mul (‖B‖ * ‖g₁ - g₀‖))
      simp only [Pi.sub_apply] at hsum
      rw [hsum, integral_const_mul, integral_const_mul]

/-- Actual L1 continuity is preserved by a continuous bounded coefficient. -/
theorem continuous {A : Type*} [TopologicalSpace A]
    (B : F →L[ℝ] G →L[ℝ] H) (f : A → OriginSpace d → F)
    (g : A → (OriginSpace d →ᵇ G)) (hf : EAS.L1Continuous f) (hg : Continuous g) :
    EAS.L1Continuous (fun a x => B (f a x) (g a x)) := by
  refine ⟨fun a => integrable B (f a) (g a) (hf.integrable a), ?_⟩
  intro a
  have hgb := (hg.tendsto a).norm
  have hgd := ((hg.tendsto a).sub_const (g a)).norm
  simp only [sub_self, norm_zero] at hgd
  have hlim := (((tendsto_const_nhds (x := ‖B‖)).mul hgb).mul (hf.tendsto a)).add
    (((tendsto_const_nhds (x := ‖B‖)).mul hgd).mul_const (∫ x, ‖f a x‖))
  simp only [mul_zero, zero_mul, add_zero] at hlim
  apply squeeze_zero (fun b => integral_nonneg (fun x => norm_nonneg _)) _ hlim
  intro b
  exact sub_bound B (f b) (f a) (g b) (g a) (hf.integrable b) (hf.integrable a)

end EAS.L1Bilinear

#print axioms EAS.L1Bilinear.continuous
