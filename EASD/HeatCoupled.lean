import EASD.HeatJoint
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace EAS.Mild
noncomputable section
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def coupled (D : X →L[ℝ] Y →L[ℝ] X) (A : X →L[ℝ] Y →L[ℝ] Y)
    (V : Y →L[ℝ] Y →L[ℝ] Y) : (X × Y) →L[ℝ] (X × Y) →L[ℝ] X × Y :=
  let P := ContinuousLinearMap.fst ℝ X Y
  let Q := ContinuousLinearMap.snd ℝ X Y
  post (ContinuousLinearMap.inl ℝ X Y) (-(D.bilinearComp P Q)) +
    post (ContinuousLinearMap.inr ℝ X Y) (A.bilinearComp P Q - V.bilinearComp Q Q)

theorem coupled_apply (D : X →L[ℝ] Y →L[ℝ] X) (A : X →L[ℝ] Y →L[ℝ] Y)
    (V : Y →L[ℝ] Y →L[ℝ] Y) (z w : X × Y) :
    coupled D A V z w = (-D z.1 w.2, A z.1 w.2 - V z.2 w.2) := by
  change (-D z.1 w.2, (0 : Y)) + ((0 : X), A z.1 w.2 - V z.2 w.2) = _
  simp

theorem coupled_norm (D : X →L[ℝ] Y →L[ℝ] X) (A : X →L[ℝ] Y →L[ℝ] Y)
    (V : Y →L[ℝ] Y →L[ℝ] Y) {d a v : ℝ} (hd : 0 ≤ d) (ha : 0 ≤ a) (hv : 0 ≤ v)
    (hD : ∀ x y, ‖D x y‖ ≤ d * ‖x‖ * ‖y‖)
    (hA : ∀ x y, ‖A x y‖ ≤ a * ‖x‖ * ‖y‖)
    (hV : ∀ x y, ‖V x y‖ ≤ v * ‖x‖ * ‖y‖) :
    ‖coupled D A V‖ ≤ d + a + v := by
  apply ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity)
  intro z w
  rw [coupled_apply, Prod.norm_def, norm_neg]
  apply max_le
  · apply (hD _ _).trans
    exact mul_le_mul (mul_le_mul (by linarith) (norm_fst_le z) (norm_nonneg _) (by positivity))
      (norm_snd_le w) (norm_nonneg _) (by positivity)
  · apply (norm_sub_le _ _).trans
    apply (add_le_add (hA _ _) (hV _ _)).trans
    rw [add_mul (d+a),add_mul ((d+a)*‖z‖)]
    apply add_le_add
    · gcongr
      · linarith
      · exact norm_fst_le z
      · exact norm_snd_le w
    · gcongr
      · exact norm_snd_le z
      · exact norm_snd_le w

end
end EAS.Mild
#print axioms EAS.Mild.coupled
#print axioms EAS.Mild.coupled_apply
#print axioms EAS.Mild.coupled_norm