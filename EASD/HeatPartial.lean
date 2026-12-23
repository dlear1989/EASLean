import EASD.HeatOperator
import EASD.DensitySpace
open HeatEquation.WholeSpace MeasureTheory Filter
open scoped ENNReal
namespace EAS.Mild
noncomputable section
local notation "P" => EuclideanSpace ℝ
variable {n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] {t : ℝ}

def heatEval (i : Fin n) : HeatJet n 1 F →L[ℝ] F :=
  ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => P (Fin n)) F
    (fun _ => EuclideanSpace.single i 1)

theorem heatEval_norm (i : Fin n) : ‖heatEval F i‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro L
  simpa [heatEval] using L.le_opNorm (fun _ => EuclideanSpace.single i 1)

def heatPartial (ht : 0 < t) (i : Fin n) : HeatLp n p F →L[ℝ] HeatLp n p F :=
  ((heatEval F i).compLpL p volume).comp (heatJetCLM n 1 p F ht)

theorem heatPartial_ae (ht : 0 < t) (i : Fin n) (f : HeatLp n p F) :
    ⇑(heatPartial p F ht i f) =ᵐ[volume] PDE.partialDeriv i (gaussianFlow t f) := by
  refine ((heatEval F i).coeFn_compLpL (heatJetCLM n 1 p F ht f)).trans ?_
  filter_upwards [heatJet_ae n 1 p F ht f] with x hx
  simp only [hx]
  exact iteratedFDeriv_one_apply (fun _ => EuclideanSpace.single i 1)

theorem heatPartial_norm (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {t : ℝ} (ht : 0 < t) (i : Fin n),
      ‖heatPartial p F ht i‖ ≤ C * t ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨C,hC,h⟩ := heatJet_norm n 1 p F
  refine ⟨C,hC,?_⟩
  intro t ht i
  have he : ‖(heatEval F i).compLpL p (volume : Measure (P (Fin n)))‖ ≤ 1 :=
    (ContinuousLinearMap.norm_compLpL_le _).trans (heatEval_norm F i)
  apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
  exact (mul_le_of_le_one_left (norm_nonneg _) he).trans (by simpa using h ht)

end
end EAS.Mild
#print axioms EAS.Mild.heatEval
#print axioms EAS.Mild.heatEval_norm
#print axioms EAS.Mild.heatPartial
#print axioms EAS.Mild.heatPartial_ae
#print axioms EAS.Mild.heatPartial_norm