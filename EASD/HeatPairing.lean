import EASD.HeatPartial
open MeasureTheory EAS.MixedSobolev HeatEquation HeatEquation.WholeSpace Filter
open SobolevSpace.VectorValued PDE
open scoped ENNReal Convolution
namespace EAS.Mild
noncomputable section
variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {t : ℝ}

theorem translated_pairing (φ : Test n) {f : Point n → F} (hf : MemLp f p volume)
    (y : Point n) :
    (∫⁻ x, ‖φ x • f (x-y)‖ₑ) ≤
      eLpNorm φ (ENNReal.conjExponent p) volume * eLpNorm f p volume := by
  have hp : MemLp φ (ENNReal.conjExponent p) volume :=
    φ.contDiff.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport
  have hm : MeasurePreserving (fun x => x-y) volume volume := by
    simpa only [sub_eq_add_neg] using measurePreserving_add_right volume (-y)
  have he := eLpNorm_le_eLpNorm_mul_eLpNorm
    (p := ENNReal.conjExponent p) (q := p) (r := 1)
    (fun a : ℝ => fun b : F => a • b) 1 (continuous_fst.smul continuous_snd)
    hp.aestronglyMeasurable (hf.aestronglyMeasurable.comp_measurePreserving hm)
    (Eventually.of_forall fun x => by simp [nnNorm_smul])
  rw [eLpNorm_one_eq_lintegral_eNorm,
    eLpNorm_comp_measurePreserving hf.aestronglyMeasurable hm, ENNReal.coe_one, one_mul] at he
  exact he
  exact hp.aestronglyMeasurable.smul (hf.aestronglyMeasurable.comp_measurePreserving hm)

theorem kernel_test_integrable {K : Point n → ℝ} (hK : Integrable K)
    (φ : Test n) {f : Point n → F} (hf : MemLp f p volume) :
    Integrable (fun z : Point n × Point n => K z.2 • φ z.1 • f (z.1-z.2))
      (volume.prod volume) := by
  have hm : AEStronglyMeasurable
      (fun z : Point n × Point n => K z.2 • φ z.1 • f (z.1-z.2)) (volume.prod volume) :=
    hK.aestronglyMeasurable.comp_snd.smul
      ((φ.contDiff.continuous.comp continuous_fst).aestronglyMeasurable.smul
        (hf.aestronglyMeasurable.comp_quasiMeasurePreserving
          (quasiMeasurePreserving_sub volume volume)))
  refine ⟨hm, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm, lintegral_prod_symm _ hm.eNorm]
  have hp : MemLp φ (ENNReal.conjExponent p) volume :=
    φ.contDiff.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport
  apply lt_of_le_of_lt _ (ENNReal.mul_lt_top hK.hasFiniteIntegral
    (ENNReal.mul_lt_top hp.eLpNorm_lt_top hf.eLpNorm_lt_top))
  rw [← lintegral_mul_const' _ (fun a => ‖K a‖ₑ) (ENNReal.mul_lt_top hp.eLpNorm_lt_top hf.eLpNorm_lt_top).ne]
  apply lintegral_mono
  intro y
  simp only [eNorm_smul (K y)]
  rw [lintegral_const_mul' _ _ (by simp)]
  exact mul_le_mul_right (translated_pairing φ hf y) _

end
end EAS.Mild
#print axioms EAS.Mild.translated_pairing
#print axioms EAS.Mild.kernel_test_integrable