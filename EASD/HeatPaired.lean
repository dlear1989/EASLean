import EASD.HeatDensityGraph
namespace EAS.Mild
noncomputable section
variable {X Y F G : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]

def pairedBilinear (A : X →L[ℝ] Y →L[ℝ] F) (B : X →L[ℝ] Y →L[ℝ] G)
    (S : Submodule ℝ (F × G)) (h : ∀ x y, (A x y, B x y) ∈ S) :
    X →L[ℝ] Y →L[ℝ] S := by
  let L : X →ₗ[ℝ] Y →ₗ[ℝ] S := LinearMap.mk₂ ℝ
    (fun x y => (⟨(A x y,B x y), h x y⟩ : S))
    (by intro x x' y; apply Subtype.ext; simp)
    (by intro c x y; apply Subtype.ext; simp)
    (by intro x y y'; apply Subtype.ext; simp)
    (by intro c x y; apply Subtype.ext; simp)
  apply LinearMap.mkContinuous₂ L (max ‖A‖ ‖B‖)
  intro x y
  change ‖(A x y, B x y)‖ ≤ _
  rw [Prod.norm_def]
  apply max_le
  · exact (A.le_opNorm₂ x y).trans (by gcongr; exact le_max_left _ _)
  · exact (B.le_opNorm₂ x y).trans (by gcongr; exact le_max_right _ _)

theorem pairedBilinear_val (A : X →L[ℝ] Y →L[ℝ] F) (B : X →L[ℝ] Y →L[ℝ] G)
    (S : Submodule ℝ (F × G)) (h : ∀ x y, (A x y, B x y) ∈ S) (x : X) (y : Y) :
    (pairedBilinear A B S h x y).val = (A x y, B x y) := rfl

end
end EAS.Mild
#print axioms EAS.Mild.pairedBilinear
#print axioms EAS.Mild.pairedBilinear_val