import EASD.MildGlueSolution
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace EAS.Mild
noncomputable section
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
variable {T S a ε B : ℝ} (K : Kernel X ε B) (hT : 0 ≤ T) (hS : 0 ≤ S)
    (ha : 0 ≤ a) (he : a + S ≤ T)



theorem Kernel.extension_time {M : ℝ} (hm : 0 ≤ M) (hT : 0 ≤ T) :
    ∃ d : ℝ, 0 < d ∧ ∀ a s : ℝ, ∀ ha : 0 ≤ a, ∀ hs : 0 ≤ s, s ≤ d → a+s ≤ T →
      ∀ f : Path X (a+s), ‖f‖ ≤ M → ∀ u : Path X a, ‖u‖ ≤ M →
      K.Solves ha (shorten (le_add_of_nonneg_right hs) f) u →
      ∃ w : Path X (a+s), K.Solves (add_nonneg ha hs) f w ∧
        shorten (le_add_of_nonneg_right hs) w = u := by
  let A := M + B * (T + 2 * Real.sqrt (T/ε)) * M * M
  have hb := K.coefficient
  have hA : 0 ≤ A := by unfold A; positivity
  obtain ⟨d,hd,hc⟩ := K.local_time hA
  refine ⟨d,hd,?_⟩
  intro b s h0 hs hsd hmax f hf u hu heq
  have hr : ‖K.restart hs h0 f u‖ ≤ 2*A/2 := by
    rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact K.restart_bound hs h0 u f hu hf hmax
  have hh : B * (s + 2 * Real.sqrt (s/ε)) * (2*A) ≤ 1/4 := by
    have hp := K.viscosity
    exact le_trans (by gcongr) hc
  obtain ⟨v,⟨_,hv⟩,_⟩ := K.fixed_point hs (by positivity) _ hr hh
  exact ⟨glue h0 hs u v,K.glue_solution hs h0 heq ((K.solves_iff hs _ _).mpr hv),
    glue_prefix hs h0 u v⟩

omit [NormedSpace ℝ X] [CompleteSpace X] in
theorem shorten_norm (hle : S ≤ T) (u : Path X T) : ‖shorten hle u‖ ≤ ‖u‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg u)).mpr fun _ => u.norm_coe_le_norm _

theorem Kernel.continue_bounded (f : Path X T) {M : ℝ} (hf : ‖f‖ ≤ M)
    (bound : ∀ a : ℝ, ∀ ha : 0 ≤ a, ∀ h : a < T, ∀ u : Path X a,
      K.Solves ha (shorten h.le f) u → ‖u‖ ≤ M) :
    ∃ w : Path X T, K.Solves hT f w := by
  obtain ⟨d,hd,hext⟩ := K.extension_time ((norm_nonneg _).trans hf) hT
  let p := fun a : ℝ => ∀ ha : 0 ≤ a, ∀ h : a ≤ T,
    ∃ u : Path X a, K.Solves ha (shorten h f) u
  have hp : p 0 := by
    intro ha h
    refine ⟨shorten h f,?_⟩
    intro t
    rw [show t.val = 0 from le_antisymm t.property.2 t.property.1,
      intervalIntegral.integral_same,add_zero]
  have hstep : ∀ a s : ℝ, 0 ≤ a → 0 ≤ s → s ≤ d → a+s ≤ T →
      (∀ r, 0 ≤ r → r ≤ a → p r) → p (a+s) := by
    intro b s hb hs hsd hmax ih
    rcases hs.eq_or_lt with h|h
    · rw [← h,add_zero]
      exact ih b hb le_rfl
    have hlt : b < T := (lt_add_of_pos_right b h).trans_le hmax
    obtain ⟨u,hu⟩ := ih b hb le_rfl hb hlt.le
    obtain ⟨w,hw,_⟩ := hext b s hb hs hsd hmax (shorten hmax f)
      ((shorten_norm _ f).trans hf) u (bound b hb hlt u hu) hu
    exact fun _ _ => ⟨w,hw⟩
  exact finite_steps hd hp hstep T hT le_rfl hT le_rfl

end
end EAS.Mild
#print axioms EAS.Mild.Kernel.extension_time
#print axioms EAS.Mild.shorten_norm
#print axioms EAS.Mild.Kernel.continue_bounded