import EASD.HeatJet
open HeatEquation.WholeSpace MeasureTheory Filter
open scoped ENNReal
namespace EAS.Mild
noncomputable section
local notation "P" => EuclideanSpace ℝ
variable {t : ℝ}
variable (n k : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]

def heatJetCLM (ht : 0 < t) : HeatLp n p F →L[ℝ] HeatLp n p (HeatJet n k F) :=
  (jetLinear n k p F ht).mkContinuous
    ((jet_bound n k p F).choose * t ^ (-(k / 2 : ℝ)))
    ((jet_bound n k p F).choose_spec.2 ht)

theorem heatJet_ae (ht : 0 < t) (f : HeatLp n p F) :
    ⇑(heatJetCLM n k p F ht f) =ᵐ[volume] iteratedFDeriv ℝ k (gaussianFlow t f) :=
  (memLp_iteratedFDeriv_gaussianFlow ht Fact.out le_rfl (Lp.memLp f) k).coeFn_toLp

theorem heatJet_norm :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {t : ℝ} (ht : 0 < t),
      ‖heatJetCLM n k p F ht‖ ≤ C * t ^ (-(k / 2 : ℝ)) := by
  obtain ⟨C,hC,h⟩ := jet_bound n k p F
  exact ⟨C,hC,fun ht => ContinuousLinearMap.opNorm_le_bound _ (by positivity) (h ht)⟩

def heatLinear (ht : 0 < t) : HeatLp n p F →ₗ[ℝ] HeatLp n p F where
  toFun f := (memLp_gaussianFlow ht Fact.out le_rfl (Lp.memLp f)).toLp _
  map_add' f g := by
    rw [← MemLp.toLp_add]
    apply MemLp.toLp_congr
    rw [heat_add ht]
  map_smul' c f := by
    simp only [RingHom.id_apply]
    rw [← MemLp.toLp_const_smul]
    apply MemLp.toLp_congr
    rw [heat_smul ht]

theorem heat_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {t : ℝ} (ht : 0 < t) (f : HeatLp n p F),
      ‖heatLinear n p F ht f‖ ≤ C * ‖f‖ := by
  obtain ⟨C,hC,h⟩ := jet_bound n 0 p F
  refine ⟨C,hC,?_⟩
  intro t ht f
  have hb := h ht f
  simp only [heatLinear,jetLinear,LinearMap.coe_mk,AddHom.coe_mk,Lp.norm_toLp,
    Nat.cast_zero,zero_div,neg_zero,Real.rpow_zero,mul_one] at hb ⊢
  rw [eLpNorm_congr_norm_ae
    (memLp_iteratedFDeriv_gaussianFlow ht Fact.out le_rfl (Lp.memLp f) 0).aestronglyMeasurable
    (memLp_gaussianFlow ht Fact.out le_rfl (Lp.memLp f)).aestronglyMeasurable (Eventually.of_forall fun x =>
    norm_iteratedFDeriv_zero (𝕜 := ℝ) (f := gaussianFlow t f) (x := x))] at hb
  exact hb

def heatCLM (ht : 0 < t) : HeatLp n p F →L[ℝ] HeatLp n p F :=
  (heatLinear n p F ht).mkContinuous (heat_bound n p F).choose
    ((heat_bound n p F).choose_spec.2 ht)

theorem heat_ae (ht : 0 < t) (f : HeatLp n p F) :
    ⇑(heatCLM n p F ht f) =ᵐ[volume] gaussianFlow t f :=
  (memLp_gaussianFlow ht Fact.out le_rfl (Lp.memLp f)).coeFn_toLp

theorem heat_norm :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {t : ℝ} (ht : 0 < t), ‖heatCLM n p F ht‖ ≤ C := by
  obtain ⟨C,hC,h⟩ := heat_bound n p F
  exact ⟨C,hC,fun ht => ContinuousLinearMap.opNorm_le_bound _ hC (h ht)⟩

end
end EAS.Mild
#print axioms EAS.Mild.heatJetCLM
#print axioms EAS.Mild.heatJet_ae
#print axioms EAS.Mild.heatJet_norm
#print axioms EAS.Mild.heatLinear
#print axioms EAS.Mild.heat_bound
#print axioms EAS.Mild.heatCLM
#print axioms EAS.Mild.heat_ae
#print axioms EAS.Mild.heat_norm