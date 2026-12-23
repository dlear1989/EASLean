import EAS.CoordinateDual
import PDE.Spaces.Sobolev.Inequalities.Morrey.Endpoint.WeakGradient
import PDE.Spaces.Sobolev.Calculus.Differentiation.WeakToClassical
namespace EAS.Second
open MeasureTheory Set Metric
open scoped NNReal
noncomputable section
variable {d : ℕ} {σ : ℝ} {M U : ℝ} {K H R : ℝ≥0}
local notation "X" => OriginSpace d

open SobolevSpace
def dimScale (d : ℕ) (K : ℝ≥0) : ℝ≥0 := ∑ _ : Fin (d+1), K

/-- Componentwise weak gradient with a prescribed uniform bound. -/
def First (f : X → ℝ) (g : Fin (d+1) → X → ℝ) (K : ℝ≥0) : Prop :=
  (∀ i, HasWeakDerivativeOn univ [i] f (g i)) ∧ ∀ i, ∀ᵐ x ∂volume, ‖g i x‖ ≤ (K:ℝ)

theorem First.rep {f : X → ℝ} {g : Fin (d+1) → X → ℝ}
    (h : First f g K) :
    ∃ r : X → ℝ, LipschitzWith (dimScale d K) r ∧ r =ᵐ[volume] f := by
  have hf := (h.1 0).locallyIntegrable_f
  simp only [locallyIntegrableOn_univ] at hf
  exact SobolevSpace.exists_lipschitzWith_ae_eq_of_weak_derivative_bound hf g h.1
    (fun _ => K) h.2

theorem uniform_rep {f r : X → ℝ} (hc : Continuous r) (he : r =ᵐ[volume] f)
    (hb : ∀ᵐ x ∂volume, ‖f x‖ ≤ M) (x : X) : |r x| ≤ M := by
  have ha : (fun y => max ‖r y‖ M) =ᵐ[volume] fun _ => M := by
    filter_upwards [hb,he] with y hy h
    exact max_eq_right (h.symm ▸ hy)
  rw [← Real.norm_eq_abs]
  exact max_eq_right_iff.mp (congrFun (Measure.eq_of_ae_eq ha
    (hc.norm.max continuous_const) continuous_const) x)

theorem First.rep_two {f : X → ℝ} {g : Fin (d+1) → X → ℝ}
    {b : Fin (d+1) → Fin (d+1) → X → ℝ}
    (h : First f g K) (hh : ∀ i, First (g i) (b i) H) :
    ∃ r : X → ℝ, ∃ D : X → X →L[ℝ] ℝ, LipschitzWith (dimScale d K) r ∧
      r =ᵐ[volume] f ∧ (∀ x, HasFDerivAt r (D x) x) ∧
      LipschitzWith (dimScale d (dimScale d H)) D := by
  obtain ⟨r,hr,he⟩ := h.rep
  choose q hq eq using fun i => (hh i).rep
  let D (x : X) := innerSL ℝ (WithLp.toLp 2 (fun i => q i x) : X)
  refine ⟨r,D,hr,he,?_,?_⟩
  · intro x
    apply Approximation.hasFDerivAt_of_continuous_weakPartialDerivatives
      (g:=q) hr.continuous (fun i => (hq i).continuous)
    intro i
    apply (h.1 i).congr_ae
    · simpa only [domainMeasure,Measure.restrict_univ] using he.symm
    · simpa only [domainMeasure,Measure.restrict_univ] using (eq i).symm
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm]
    refine (CoordinateDual.norm_le_sum _).trans ?_
    have e (a : X) (i : Fin (d+1)) : D a (EuclideanSpace.single i 1) = q i a := by
      simp [D,innerSL_apply_apply,PiLp.inner_apply,PiLp.single_apply]
    change _ ≤ ((∑ _ : Fin (d+1), dimScale d H : ℝ≥0) : ℝ)*dist x y
    rw [NNReal.coe_sum,Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    rw [sub_apply,e,e,← Real.dist_eq]
    exact (hq i).dist_le_mul x y

end
end EAS.Second
#print axioms EAS.Second.First.rep_two

