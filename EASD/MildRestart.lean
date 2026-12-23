import EASD.MildHistory
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace EAS.Mild
noncomputable section
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
variable {T S a ε B : ℝ} (K : Kernel X ε B) (hT : 0 ≤ T) (hS : 0 ≤ S)
    (ha : 0 ≤ a) (he : a + S ≤ T)



theorem Kernel.solves_residual_iff (u f : Path X T) :
    K.Solves hT f u ↔ K.residual hT u = f := by
  rw [K.solves_iff,Kernel.residual,sub_eq_iff_eq_add,eq_comm]
  rfl

theorem Kernel.residual_prefix (hle : a ≤ T) (u : Path X T) :
    shorten hle (K.residual hT u) = K.residual ha (shorten hle u) :=
  ((K.solves_residual_iff ha _ _).mp
    (K.shorten_solution hT ha hle (K.solves_residual hT u))).symm

theorem Kernel.prefix_of_solution {u : Path X a} {f : Path X (a+S)}
    (hu : K.Solves ha (shorten (le_add_of_nonneg_right hS) f) u)
    {w : Path X (a+S)} (hw : shorten (le_add_of_nonneg_right hS) w = u)
    (t : Icc (0:ℝ) (a+S)) (ht : t.val ≤ a) :
    K.residual (add_nonneg ha hS) w t = f t := by
  have hh := K.residual_prefix (add_nonneg ha hS) ha (le_add_of_nonneg_right hS) w
  rw [hw,(K.solves_residual_iff ha _ _).mp hu] at hh
  exact congrArg (fun z : Path X a => z ⟨t.val,t.property.1,ht⟩) hh

def Kernel.restart (hS : 0 ≤ S) (ha : 0 ≤ a) (f : Path X (a+S)) (u : Path X a) :=
  segment ha (le_refl (a+S)) f +
    K.history (add_nonneg ha hS) hS ha (le_refl (a+S)) (freeze ha (a+S) u)

theorem Kernel.restart_initial {u : Path X a} {f : Path X (a+S)}
    (hu : K.Solves ha (shorten (le_add_of_nonneg_right hS) f) u) :
    K.restart hS ha f u ⟨0,le_rfl,hS⟩ = u ⟨a,ha,le_rfl⟩ := by
  let t := slide ha (le_refl (a+S)) ⟨0,le_rfl,hS⟩
  have ht : t.val = a := add_zero _
  have hw : shorten (le_add_of_nonneg_right hS) (freeze ha (a+S) u) = u :=
    ContinuousMap.ext fun s => congrArg u (projIcc_val ha s)
  have hh := K.prefix_of_solution hS ha hu hw t ht.le
  rw [Kernel.residual,ContinuousMap.sub_apply,sub_eq_iff_eq_add] at hh
  unfold Kernel.restart
  rw [ContinuousMap.add_apply,K.history_zero]
  change f t + _ = _
  rw [← hh]
  change u (projIcc 0 a ha t.val) = _
  rw [ht,projIcc_of_right_le ha le_rfl]

end
end EAS.Mild
#print axioms EAS.Mild.Kernel.solves_residual_iff
#print axioms EAS.Mild.Kernel.residual_prefix
#print axioms EAS.Mild.Kernel.prefix_of_solution
#print axioms EAS.Mild.Kernel.restart
#print axioms EAS.Mild.Kernel.restart_initial