import EAS.OriginIntegral

namespace EAS

open MeasureTheory Filter
open scoped Topology

/-- Continuity in the actual L1 distance, retaining pointwise representatives.
This avoids replacing the classical fields by equivalence classes. -/
structure L1Continuous {d : ℕ} {A F : Type*} [TopologicalSpace A]
    [NormedAddCommGroup F] (f : A → OriginSpace d → F) : Prop where
  integrable : ∀ a, Integrable (f a)
  tendsto : ∀ a, Tendsto (fun b => ∫ x, ‖f b x - f a x‖) (𝓝 a) (𝓝 0)

namespace L1Continuous

variable {d : ℕ} {A B F : Type*} [TopologicalSpace A] [TopologicalSpace B]
  [NormedAddCommGroup F] {f g : A → OriginSpace d → F}

theorem comp (hf : L1Continuous f) (p : B → A) (hp : Continuous p) :
    L1Continuous (fun b => f (p b)) :=
  ⟨fun b => hf.integrable (p b), fun b => (hf.tendsto (p b)).comp (hp.tendsto b)⟩

/-- L1 continuity gives continuity of the norm integral. -/
theorem continuous_mass (hf : L1Continuous f) : Continuous (fun a => ∫ x, ‖f a x‖) := by
  apply continuous_iff_continuousAt.mpr
  intro a
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero (fun b => norm_nonneg _) _ (hf.tendsto a)
  intro b
  rw [← integral_sub (hf.integrable b).norm (hf.integrable a).norm]
  calc
    _ ≤ ∫ x, ‖‖f b x‖ - ‖f a x‖‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, ‖f b x - f a x‖ := by
      apply integral_mono ((hf.integrable b).norm.sub (hf.integrable a).norm).norm
        ((hf.integrable b).sub (hf.integrable a)).norm
      intro x
      simpa only [Real.norm_eq_abs, Pi.sub_apply] using abs_norm_sub_norm_le (f b x) (f a x)

theorem neg (hf : L1Continuous f) : L1Continuous (fun a x => -f a x) := by
  refine ⟨fun a => (hf.integrable a).neg, ?_⟩
  intro a
  simpa only [neg_sub_neg, norm_sub_rev] using hf.tendsto a

theorem add (hf : L1Continuous f) (hg : L1Continuous g) :
    L1Continuous (fun a x => f a x + g a x) := by
  refine ⟨fun a => (hf.integrable a).add (hg.integrable a), ?_⟩
  intro a
  have hlim := (hf.tendsto a).add (hg.tendsto a)
  simp only [add_zero] at hlim
  apply squeeze_zero (fun b => integral_nonneg (fun x => norm_nonneg _)) _ hlim
  intro b
  have hsum := integral_add ((hf.integrable b).sub (hf.integrable a)).norm
    ((hg.integrable b).sub (hg.integrable a)).norm
  simp only [Pi.sub_apply] at hsum
  rw [← hsum]
  apply integral_mono (((hf.integrable b).add (hg.integrable b)).sub
    ((hf.integrable a).add (hg.integrable a))).norm
    (((hf.integrable b).sub (hf.integrable a)).norm.add
      ((hg.integrable b).sub (hg.integrable a)).norm)
  intro x
  change ‖(f b x + g b x) - (f a x + g a x)‖ ≤ ‖f b x - f a x‖ + ‖g b x - g a x‖
  have heq : (f b x + g b x) - (f a x + g a x) = (f b x - f a x) + (g b x - g a x) := by abel
  rw [heq]
  exact norm_add_le _ _

theorem sub (hf : L1Continuous f) (hg : L1Continuous g) :
    L1Continuous (fun a x => f a x - g a x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

end L1Continuous
end EAS

#print axioms EAS.L1Continuous.continuous_mass
#print axioms EAS.L1Continuous.sub
