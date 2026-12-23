import EASD.MildBilinear
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace EAS.Mild
noncomputable section
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [CompleteSpace X]
variable {T ε B : ℝ}

namespace Kernel
variable (K : Kernel X ε B) (hT : 0 ≤ T)

def step (f u : Path X T) := f + K.duhamel hT u u

theorem step_bound {R : ℝ} (hr : 0 ≤ R) (f : Path X T) (hf : ‖f‖ ≤ R/2)
    (hs : B * (T + 2 * Real.sqrt (T/ε)) * R ≤ 1/4)
    {u : Path X T} (hu : ‖u‖ ≤ R) : ‖K.step hT f u‖ ≤ R := by
  have hb := K.coefficient
  apply (norm_add_le _ _).trans
  apply (add_le_add hf (K.duhamel_norm hT u u)).trans
  calc
    _ ≤ R/2 + B * (T + 2 * Real.sqrt (T/ε)) * R * R := by gcongr
    _ ≤ R := by linarith only [hr,mul_le_mul_of_nonneg_right hs hr]

theorem step_contract {R : ℝ} (f : Path X T)
    (hs : B * (T + 2 * Real.sqrt (T/ε)) * R ≤ 1/4)
    {u v : Path X T} (hu : ‖u‖ ≤ R) (hv : ‖v‖ ≤ R) :
    ‖K.step hT f u - K.step hT f v‖ ≤ (1/2:ℝ) * ‖u-v‖ := by
  have hb := K.coefficient
  unfold step
  rw [add_sub_add_left_eq_sub,K.duhamel_sub]
  apply (norm_add_le _ _).trans
  apply (add_le_add (K.duhamel_norm hT (u-v) u) (K.duhamel_norm hT v (u-v))).trans
  let L := B * (T + 2 * Real.sqrt (T/ε))
  have hl : 0 ≤ L := by unfold L; positivity
  calc
    _ ≤ L*‖u-v‖*R + L*R*‖u-v‖ := by gcongr
    _ = 2*(L*R)*‖u-v‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by change 2*(L*R) ≤ _; unfold L; linarith) (norm_nonneg _)

theorem fixed_point {R : ℝ} (hr : 0 ≤ R) (f : Path X T) (hf : ‖f‖ ≤ R/2)
    (hs : B * (T + 2 * Real.sqrt (T/ε)) * R ≤ 1/4) :
    ∃! u : Path X T, ‖u‖ ≤ R ∧ K.step hT f u = u := by
  let D := {u : Path X T | ‖u‖ ≤ R}
  have hclosed : IsClosed D := isClosed_le continuous_norm continuous_const
  let : CompleteSpace D := hclosed.isComplete.completeSpace_coe
  let : Nonempty D := ⟨⟨0,by change ‖(0 : Path X T)‖ ≤ R; simpa using hr⟩⟩
  let F : D → D := fun u => ⟨K.step hT f u.val,K.step_bound hT hr f hf hs u.property⟩
  have hF : ContractingWith (1/2 : ℝ≥0) F := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun u v => ?_⟩
    rw [Subtype.dist_eq,Subtype.dist_eq,dist_eq_norm,dist_eq_norm]
    simpa only [NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat] using
      K.step_contract hT f hs u.property v.property
  let w := ContractingWith.fixedPoint F hF
  refine ⟨w.val,⟨w.property,congrArg Subtype.val (hF.fixedPoint_isFixedPt)⟩,?_⟩
  intro u hu
  have he : Function.IsFixedPt F (⟨u,hu.1⟩ : D) := Subtype.ext hu.2
  exact congrArg Subtype.val (hF.fixedPoint_unique he)
end Kernel

end
end EAS.Mild
#print axioms EAS.Mild.Kernel.step_bound
#print axioms EAS.Mild.Kernel.step_contract
#print axioms EAS.Mild.Kernel.fixed_point