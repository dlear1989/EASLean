import FirstBridge
namespace EAS.SecondReview
open MeasureTheory Set SobolevSpace EAS.HomogeneousInterpolation
open scoped NNReal
noncomputable section
variable {d : ℕ} {σ : ℝ}
local notation "X" => OriginSpace d

/-- eq:A-first-full in majorant form. The W¹,∞ norm uses the maximum of
the field norm and the absolute values of its first partials. -/
theorem first_uniform (hs : 0 < σ) (hd : σ < (d:ℝ)+1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M K : ℝ≥0) (ρ : X → ℝ) (u : X → X)
      (g : Fin (d+1) → Fin (d+1) → X → ℝ),
      Integrable ρ → (∀ᵐ a ∂volume, ‖ρ a‖ ≤ (M:ℝ)) →
      (∀ᵐ a ∂volume, ‖u a‖ ≤ (K:ℝ)) →
      (∀ l, First (fun x => u x l) (g l) K) →
      ∃ b : Fin (d+1) → Fin (d+1) → X → ℝ,
        (∀ l i, HasWeakDerivativeOn univ [i] (fun x => physicalAlignment σ ρ u x l) (b l i)) ∧
        ∀ᵐ x ∂volume, max ‖physicalAlignment σ ρ u x‖ ‖fun l i => b l i x‖ ≤
          C * (M + (∫ y, |ρ y|)) * K := by
  let n := ((d+1:ℕ):ℝ)
  let J := ∫ z : X, nearKernel σ z
  let T := max J 1
  let D := max (2*n) (2*(σ+1)*n*n)
  have hn : 0 ≤ n := by unfold n; positivity
  have ht : 1 ≤ T := le_max_right _ _
  have ht0 : 0 ≤ T := zero_le_one.trans ht
  have hd0 : 0 ≤ D := le_trans (by positivity : 0 ≤ 2*n) (le_max_left _ _)
  refine ⟨D*T, mul_nonneg hd0 ht0, fun M K ρ u g hi hm hu hg => ?_⟩
  obtain ⟨hz,hg'⟩ := alignment_first_full hs hd hi hm hu hg
  simp only [max_eq_left M.coe_nonneg,max_eq_left K.coe_nonneg] at hz hg'
  choose b hb hbb using hg'
  let m := ∫ y, |ρ y|
  have hm0 : 0 ≤ m := integral_nonneg fun _ => abs_nonneg _
  have hL : Mild.kernelSize σ M ρ ≤ T * (M + m) := by
    change (M:ℝ)*J + m ≤ _
    rw [mul_add,mul_comm T (M:ℝ)]
    exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) M.coe_nonneg)
      (le_mul_of_one_le_left hm0 ht)
  have aux (a : ℝ) (ha : 0 ≤ a) (had : a ≤ D) :
      a * Mild.kernelSize σ M ρ * K ≤ D*T*(M+m)*K := by
    rw [mul_assoc D T]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hL ha).trans
      (mul_le_mul_of_nonneg_right had (by positivity))) K.coe_nonneg
  refine ⟨b,hb,?_⟩
  have hall := ae_all_iff.mpr fun l => ae_all_iff.mpr (hbb l)
  filter_upwards [hz,hall] with x hx h
  apply max_le
  · apply hx.trans
    exact (by ring : Mild.kernelSize σ M ρ * (2*(n*K)) =
      (2*n) * Mild.kernelSize σ M ρ * K).le.trans
        (aux _ (by positivity) (le_max_left _ _))
  · have hp : 0 ≤ D*T*(M+m)*K := by positivity
    apply (pi_norm_le_iff_of_nonneg hp).mpr
    intro l
    apply (pi_norm_le_iff_of_nonneg hp).mpr
    intro i
    apply (h l i).trans
    exact (by ring : 2*(σ+1)*Mild.kernelSize σ M ρ*(n*(n*K)) =
      (2*(σ+1)*n*n)*Mild.kernelSize σ M ρ*K).le.trans
        (aux _ (by positivity) (le_max_right _ _))
end
end EAS.SecondReview
#print axioms EAS.SecondReview.first_uniform
