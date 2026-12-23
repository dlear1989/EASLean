import EASD.MildRestart
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace EAS.Mild
noncomputable section
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
variable {T S a ε B : ℝ} (K : Kernel X ε B) (hT : 0 ≤ T) (hS : 0 ≤ S)
    (ha : 0 ≤ a) (he : a + S ≤ T)



theorem Kernel.glue_solution {u : Path X a} {v : Path X S} {f : Path X (a+S)}
    (hu : K.Solves ha (shorten (le_add_of_nonneg_right hS) f) u)
    (hv : K.Solves hS (K.restart hS ha f u) v) :
    K.Solves (add_nonneg ha hS) f (glue ha hS u v) := by
  let w := glue ha hS u v
  have hv0 := (K.initial hS hv).trans (K.restart_initial hS ha hu)
  have heq : segment ha (le_refl (a+S)) (K.residual (add_nonneg ha hS) w) =
      segment ha (le_refl (a+S)) f := by
    have hh := K.history_congr (add_nonneg ha hS) hS ha (le_refl (a+S))
      (glue_before hS ha u v)
    change K.residual hS (segment ha (le_refl (a+S)) w) - _ = _ at hh
    rw [show segment ha (le_refl (a+S)) w = v from glue_after hS ha u v hv0,
      (K.solves_residual_iff hS _ _).mp hv,Kernel.restart] at hh
    exact (add_left_cancel ((sub_eq_iff_eq_add.mp hh).symm.trans (add_comm _ _)))
  apply (K.solves_residual_iff _ _ _).mpr
  ext t
  rcases le_total t.val a with ht|ht
  · exact K.prefix_of_solution hS ha hu (glue_prefix hS ha u v) t ht
  let s : Icc (0:ℝ) S := ⟨t.val-a,sub_nonneg.mpr ht,
    sub_le_iff_le_add'.mpr t.property.2⟩
  have het : t = slide ha (le_refl (a+S)) s := Subtype.ext (add_sub_cancel _ _).symm
  rw [het]
  exact congrArg (fun z : Path X S => z s) heq

theorem Kernel.restart_bound {M : ℝ} (u : Path X a) (f : Path X (a+S))
    (hu : ‖u‖ ≤ M) (hf : ‖f‖ ≤ M) (hmax : a+S ≤ T) :
    ‖K.restart hS ha f u‖ ≤ M + B * (T + 2 * Real.sqrt (T/ε)) * M * M := by
  have hb := K.coefficient
  have hp := K.viscosity
  have hm := (norm_nonneg u).trans hu
  have hh := (freeze_norm (T := a+S) ha u).trans hu
  apply (norm_add_le _ _).trans
  apply add_le_add ((segment_norm _ _ _).trans hf)
  apply (K.history_bound _ _ _ _ _).trans
  have ht := (add_nonneg ha hS).trans hmax
  gcongr

end
end EAS.Mild
#print axioms EAS.Mild.Kernel.glue_solution
#print axioms EAS.Mild.Kernel.restart_bound