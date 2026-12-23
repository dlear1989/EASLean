import EASD.HeatLinear
open HeatEquation.WholeSpace MeasureTheory Filter
open scoped ENNReal
namespace EAS.Mild
noncomputable section
local notation "P" => EuclideanSpace ℝ
variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {t : ℝ}

abbrev HeatJet (n k : ℕ) (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :=
  P (Fin n) [×k]→L[ℝ] F

def jetLinear (n k : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] (ht : 0 < t) :
    HeatLp n p F →ₗ[ℝ] HeatLp n p (HeatJet n k F) where
  toFun f := (memLp_iteratedFDeriv_gaussianFlow ht Fact.out le_rfl (Lp.memLp f) k).toLp _
  map_add' f g := by
    rw [← MemLp.toLp_add]
    apply MemLp.toLp_congr
    rw [heat_add ht, iteratedFDeriv_add
      ((contDiff_gaussianFlow ht Fact.out (Lp.memLp f)).of_le (by simp))
      ((contDiff_gaussianFlow ht Fact.out (Lp.memLp g)).of_le (by simp))]
  map_smul' c f := by
    simp only [RingHom.id_apply]
    rw [← MemLp.toLp_const_smul]
    apply MemLp.toLp_congr
    rw [heat_smul ht]
    exact Eventually.of_forall fun x => iteratedFDeriv_const_smul_apply
      (((contDiff_gaussianFlow ht Fact.out (Lp.memLp f)).of_le (by simp)).contDiffAt)

theorem jet_bound (n k : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {t : ℝ} (ht : 0 < t) (f : HeatLp n p F),
      ‖jetLinear n k p F ht f‖ ≤ C * t ^ (-(k / 2 : ℝ)) * ‖f‖ := by
  obtain ⟨C,hC,h⟩ := eLpNorm_iteratedFDeriv_gaussianFlow_le
    (n := n) (E := F) k (Fact.out : 1 ≤ p) le_rfl
  refine ⟨C.toReal, ENNReal.toReal_nonneg, ?_⟩
  intro t ht f
  have hb := h ht (Lp.memLp f)
  simp only [sub_self,mul_zero,sub_zero] at hb
  have hl := ENNReal.toReal_mono (ENNReal.mul_lt_top
    (ENNReal.mul_lt_top hC.lt_top ENNReal.ofReal_lt_top)
    (Lp.memLp f).eLpNorm_lt_top).ne hb
  simp only [jetLinear,LinearMap.coe_mk,AddHom.coe_mk,Lp.norm_toLp]
  rw [Lp.norm_def f]
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg ht.le _)] using hl

end
end EAS.Mild
#print axioms EAS.Mild.jetLinear
#print axioms EAS.Mild.jet_bound