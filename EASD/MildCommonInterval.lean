import EASD.MildUnique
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



def shorten (hle : S ≤ T) (u : Path X T) : Path X S :=
  ⟨fun t => u ⟨t.val,t.property.1,t.property.2.trans hle⟩,
    u.continuous.comp (continuous_subtype_val.subtype_mk _)⟩

omit [CompleteSpace X] in
theorem Kernel.shorten_solution (hle : S ≤ T) {f u : Path X T} (hu : K.Solves hT f u) :
    K.Solves hS (shorten hle f) (shorten hle u) := by
  intro t
  let x : Icc (0:ℝ) T := ⟨t.val,t.property.1,t.property.2.trans hle⟩
  change u x = f x + _
  rw [hu x]
  congr 1
  apply intervalIntegral.integral_congr
  intro r hr
  change r ∈ uIcc 0 t.val at hr
  rw [uIcc_of_le t.property.1] at hr
  have hh : r ∈ Icc 0 S := ⟨hr.1,hr.2.trans t.property.2⟩
  dsimp only
  rw [projIcc_of_mem hS hh,projIcc_of_mem hT ⟨hh.1,hh.2.trans hle⟩]
  rfl

theorem common_interval {U : ℝ} (hU : 0 ≤ U)
    (hc : Compatible K L P Q) {f u : Path X T} {g v : Path Y U}
    (hf : ∀ t : Icc (0:ℝ) T, ∀ s : Icc (0:ℝ) U, t.val = s.val → P (f t) = Q (g s))
    (hu : K.Solves hT f u) (hv : L.Solves hU g v)
    (t : Icc (0:ℝ) T) (s : Icc (0:ℝ) U) (heq : t.val = s.val) : P (u t) = Q (v s) := by
  have hl := min_le_left T U
  have hr := min_le_right T U
  have h0 := le_min hT hU
  have hh := compare_solutions K h0 L P Q hc (fun _ => hf _ _ rfl)
    (K.shorten_solution hT h0 hl hu) (L.shorten_solution hU h0 hr hv)
  let r : Icc (0:ℝ) (min T U) :=
    ⟨t.val,t.property.1,le_min t.property.2 (heq.trans_le s.property.2)⟩
  have hs : s = ⟨r.val,r.property.1,r.property.2.trans hr⟩ := Subtype.ext heq.symm
  rw [hs]
  exact hh r

end
end EAS.Mild
#print axioms EAS.Mild.shorten
#print axioms EAS.Mild.Kernel.shorten_solution
#print axioms EAS.Mild.common_interval