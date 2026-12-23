import EASD.HeatFluxGraph
namespace EAS.Mild
noncomputable section
variable {X Y F G : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]


theorem paired_bound (S : Submodule ℝ (F × G))
    (A : ∀ {t : ℝ}, 0 < t → X →L[ℝ] Y →L[ℝ] F)
    (B : ∀ {t : ℝ}, 0 < t → X →L[ℝ] Y →L[ℝ] G)
    (h : ∀ {t : ℝ} (ht : 0 < t) (x : X) (y : Y), (A ht x y, B ht x y) ∈ S)
    (hA : ∃ C : ℝ, 0 ≤ C ∧ ∀ {t : ℝ} (ht : 0 < t) (x : X) (y : Y),
      ‖A ht x y‖ ≤ C * t ^ (-(1/2 : ℝ)) * ‖x‖ * ‖y‖)
    (hB : ∃ C : ℝ, 0 ≤ C ∧ ∀ {t : ℝ} (ht : 0 < t) (x : X) (y : Y),
      ‖B ht x y‖ ≤ C * t ^ (-(1/2 : ℝ)) * ‖x‖ * ‖y‖) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {t : ℝ} (ht : 0 < t) (x : X) (y : Y),
      ‖pairedBilinear (A ht) (B ht) S (h ht) x y‖ ≤ C * t ^ (-(1/2 : ℝ)) * ‖x‖ * ‖y‖ := by
  obtain ⟨P,hP,hp⟩ := hA
  obtain ⟨Q,hQ,hq⟩ := hB
  refine ⟨max P Q, le_max_of_le_left hP, ?_⟩
  intro t ht x y
  change max ‖A ht x y‖ ‖B ht x y‖ ≤ _
  apply max_le
  · exact (hp ht x y).trans (by gcongr; exact le_max_left _ _)
  · exact (hq ht x y).trans (by gcongr; exact le_max_right _ _)

end
end EAS.Mild
#print axioms EAS.Mild.paired_bound