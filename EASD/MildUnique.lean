import EASD.MildComparison
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace EAS.Mild
noncomputable section
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
variable {T S a ε B : ℝ} (K : Kernel X ε B) (hT : 0 ≤ T) (hS : 0 ≤ S)
    (ha : 0 ≤ a) (he : a + S ≤ T)



variable {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
variable {C : ℝ} (L : Kernel Y ε C) (P : X →L[ℝ] Z) (Q : Y →L[ℝ] Z)


theorem compare_solutions (hc : Compatible K L P Q) {f u : Path X T} {g v : Path Y T}
    (hf : Related P Q f g) (hu : K.Solves hT f u) (hv : L.Solves hT g v) :
    Related P Q u v := by
  let M := max ‖u‖ ‖v‖
  have hm : 0 ≤ M := (norm_nonneg u).trans (le_max_left _ _)
  obtain ⟨d,hd,h1,h2⟩ := paired_time K L (by positivity : 0 ≤ 2*M)
  rw [← mul_assoc (2:ℝ) 2 M,show (2:ℝ)*2 = 4 by norm_num] at h1 h2
  let p := fun r : ℝ => ∀ t : Icc (0:ℝ) T, t.val = r → P (u t) = Q (v t)
  have h0 : p 0 := by
    intro t ht
    have he : t = ⟨0,le_rfl,hT⟩ := Subtype.ext ht
    rw [he,K.initial hT hu,L.initial hT hv,hf]
  have hstep : ∀ a s : ℝ, 0 ≤ a → 0 ≤ s → s ≤ d → a+s ≤ T →
      (∀ r, 0 ≤ r → r ≤ a → p r) → p (a+s) := by
    intro b l hb hl hld he ih t ht
    have hp (x : Icc (0:ℝ) T) (hx : x.val ≤ b) : P (u x) = Q (v x) :=
      ih _ x.property.1 hx x rfl
    have hr := residual_related K hT hl hb he L P Q hc hf hu hv hp
    have hh := local_comparison K hl L P Q hc hm
      ((segment_norm hb he u).trans (le_max_left _ _))
      ((segment_norm hb he v).trans (le_max_right _ _))
      (K.smaller_time hm hld h1) (L.smaller_time hm hld h2) hr
    have het : t = slide hb he ⟨l,hl,le_rfl⟩ := Subtype.ext ht
    rw [het]
    exact hh ⟨l,hl,le_rfl⟩
  intro t
  exact finite_steps hd h0 hstep _ t.property.1 t.property.2 t rfl

theorem Kernel.unique_solution {f u v : Path X T} (hu : K.Solves hT f u)
    (hv : K.Solves hT f v) : u = v := by
  have hh := compare_solutions K hT K (ContinuousLinearMap.id ℝ X)
    (ContinuousLinearMap.id ℝ X) (fun _ _ x y h => by change x = y at h; rw [h])
    (fun _ => rfl) hu hv
  exact ContinuousMap.ext hh

end
end EAS.Mild
#print axioms EAS.Mild.compare_solutions
#print axioms EAS.Mild.Kernel.unique_solution