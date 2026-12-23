import EASD.ViscousCommon
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace EAS.Mild
noncomputable section
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
variable {T S a ε B : ℝ} (K : Kernel X ε B) (hT : 0 ≤ T) (hS : 0 ≤ S)
    (ha : 0 ≤ a) (he : a + S ≤ T)


def freeze (ha : 0 ≤ a) (T : ℝ) (u : Path X a) : Path X T :=
  ⟨fun t => u (projIcc 0 a ha t.val),u.continuous.comp
    (continuous_projIcc.comp continuous_subtype_val)⟩

omit [CompleteSpace X] [NormedSpace ℝ X] in
theorem freeze_norm (u : Path X a) : ‖freeze ha T u‖ ≤ ‖u‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg u)).mpr fun _ => u.norm_coe_le_norm _

def glue (ha : 0 ≤ a) (hS : 0 ≤ S) (u : Path X a) (v : Path X S) : Path X (a+S) :=
  ⟨fun t => freeze ha (a+S) u t + v (projIcc 0 S hS (t.val-a)) - v ⟨0,le_rfl,hS⟩,
    ((freeze ha (a+S) u).continuous.add (v.continuous.comp (continuous_projIcc.comp
      (continuous_subtype_val.sub continuous_const)))).sub continuous_const⟩

omit [CompleteSpace X] [NormedSpace ℝ X] in
theorem glue_before (u : Path X a) (v : Path X S)
    (t : Icc (0:ℝ) (a+S)) (ht : t.val ≤ a) :
    glue ha hS u v t = freeze ha (a+S) u t := by
  simp only [glue,ContinuousMap.coe_mk,projIcc_of_le_left hS (sub_nonpos.mpr ht),add_sub_cancel_right]

omit [CompleteSpace X] [NormedSpace ℝ X] in
theorem glue_after (u : Path X a) (v : Path X S)
    (h : v ⟨0,le_rfl,hS⟩ = u ⟨a,ha,le_rfl⟩) :
    segment ha (le_refl (a+S)) (glue ha hS u v) = v := by
  ext t
  change u (projIcc 0 a ha (a+t.val)) + v (projIcc 0 S hS (a+t.val-a)) - v _ = v t
  rw [projIcc_of_right_le ha (le_add_of_nonneg_right t.property.1),add_sub_cancel_left,
    projIcc_val,h]
  abel

omit [CompleteSpace X] [NormedSpace ℝ X] in
theorem glue_prefix (u : Path X a) (v : Path X S) :
    shorten (le_add_of_nonneg_right hS) (glue ha hS u v) = u := by
  ext t
  change glue ha hS u v ⟨t.val,t.property.1,t.property.2.trans (le_add_of_nonneg_right hS)⟩ = _
  rw [glue_before hS ha u v _ t.property.2]
  exact congrArg u (projIcc_val ha t)

end
end EAS.Mild
#print axioms EAS.Mild.freeze
#print axioms EAS.Mild.freeze_norm
#print axioms EAS.Mild.glue
#print axioms EAS.Mild.glue_before
#print axioms EAS.Mild.glue_after
#print axioms EAS.Mild.glue_prefix