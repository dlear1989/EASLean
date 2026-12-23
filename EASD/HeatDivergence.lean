import EASD.HeatPartial
open HeatEquation.WholeSpace MeasureTheory Filter
open scoped ENNReal
namespace EAS.Mild
noncomputable section
local notation "P" => EuclideanSpace ℝ
variable (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] {t : ℝ}

def heatDiv (ht : 0 < t) : HeatLp n p (P (Fin n)) →L[ℝ] HeatLp n p ℝ :=
  ∑ i : Fin n, ((EuclideanSpace.proj i : P (Fin n) →L[ℝ] ℝ).compLpL p volume).comp
    (heatPartial p (P (Fin n)) ht i)

theorem heatDiv_ae (ht : 0 < t) (f : HeatLp n p (P (Fin n))) :
    ⇑(heatDiv n p ht f) =ᵐ[volume]
      fun x => ∑ i : Fin n, PDE.partialDeriv i (gaussianFlow t f) x i := by
  rw [heatDiv, sum_apply]
  refine (Lp.coeFn_fun_finsetSum _ _).trans ?_
  have hi (i : Fin n) :
      ⇑((EuclideanSpace.proj i : P (Fin n) →L[ℝ] ℝ).compLpL p volume
        (heatPartial p (P (Fin n)) ht i f)) =ᵐ[volume]
        fun x => PDE.partialDeriv i (gaussianFlow t f) x i := by
    refine (ContinuousLinearMap.coeFn_compLpL _ _).trans ?_
    filter_upwards [heatPartial_ae p (P (Fin n)) ht i f] with x hx
    rw [hx]
    rfl
  filter_upwards [ae_all_iff.mpr hi] with x hx
  exact Finset.sum_congr rfl fun i _ => hx i

theorem heatDiv_norm :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {t : ℝ} (ht : 0 < t),
      ‖heatDiv n p ht‖ ≤ C * t ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨C,hC,h⟩ := heatPartial_norm p (P (Fin n)) n
  let L := fun i : Fin n =>
    (EuclideanSpace.proj i : P (Fin n) →L[ℝ] ℝ).compLpL p (volume : Measure (P (Fin n)))
  refine ⟨∑ i, ‖L i‖ * C, Finset.sum_nonneg fun _ _ => by positivity, ?_⟩
  intro t ht
  rw [Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [mul_assoc]
  exact (ContinuousLinearMap.opNorm_comp_le (L i) _).trans
    (mul_le_mul_of_nonneg_left (h ht i) (norm_nonneg _))

end
end EAS.Mild
#print axioms EAS.Mild.heatDiv
#print axioms EAS.Mild.heatDiv_ae
#print axioms EAS.Mild.heatDiv_norm