import EASD.HeatTranslatedTest
open MeasureTheory EAS.MixedSobolev HeatEquation HeatEquation.WholeSpace Filter
open SobolevSpace.VectorValued PDE
open scoped ENNReal Convolution
namespace EAS.Mild
noncomputable section
variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {t : ℝ}

variable [CompleteSpace F] {q : ℝ≥0∞} [Fact (1 ≤ q)] {α : List (Fin n)}
    {f g : Point n → F}

theorem kernel_weak_test {K : Point n → ℝ} (hK : Integrable K)
    (hf : MemLp f p volume) (hg : MemLp g q volume)
    (hw : HasWeakDerivativeOn ⊤ α f g) (φ : Test n) :
    (∫ x, iteratedPartialDeriv α φ.toFun x • (K ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x) =
      (-1 : ℝ)^α.length • ∫ x, φ x • (K ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x := by
  change (∫ x, iteratedPartialDerivTest α φ x • _) = _
  rw [kernel_test hK _ hf, kernel_test hK _ hg, ← integral_smul]
  apply integral_congr_ae
  filter_upwards [] with y
  have hh := hw.integral_identity (shiftedTest φ y)
  simp only [SobolevSpace.domainMeasure, TopologicalSpace.Opens.coe_top, Measure.restrict_univ,
    shift_derivative] at hh
  rw [smul_comm ((-1 : ℝ)^α.length) (K y)]
  exact congrArg (fun v : F => K y • v) hh

theorem heat_weak (ht : 0 < t) (hf : MemLp f p volume) (hg : MemLp g q volume)
    (hw : HasWeakDerivativeOn ⊤ α f g) :
    HasWeakDerivativeOn ⊤ α (gaussianFlow t f) (gaussianFlow t g) := by
  refine ⟨(contDiff_gaussianFlow ht Fact.out hf).continuous.locallyIntegrable.locallyIntegrableOn _,
    (contDiff_gaussianFlow ht Fact.out hg).continuous.locallyIntegrable.locallyIntegrableOn _, ?_⟩
  intro φ
  simp only [SobolevSpace.domainMeasure, TopologicalSpace.Opens.coe_top, Measure.restrict_univ,
    gaussianFlow, ht, ite_true]
  exact kernel_weak_test (fundamentalSolutionHeat_integrable t ht) hf hg hw φ

theorem heatCLM_weak (ht : 0 < t) (u : HeatLp n p F) (v : HeatLp n q F)
    (hw : HasWeakDerivativeOn ⊤ α u v) :
    HasWeakDerivativeOn ⊤ α (heatCLM n p F ht u) (heatCLM n q F ht v) := by
  apply (heat_weak ht (Lp.memLp u) (Lp.memLp v) hw).congr_ae
  · simpa only [SobolevSpace.domainMeasure, TopologicalSpace.Opens.coe_top, Measure.restrict_univ]
      using (heat_ae n p F ht u).symm
  · simpa only [SobolevSpace.domainMeasure, TopologicalSpace.Opens.coe_top, Measure.restrict_univ]
      using (heat_ae n q F ht v).symm

end
end EAS.Mild
#print axioms EAS.Mild.kernel_weak_test
#print axioms EAS.Mild.heat_weak
#print axioms EAS.Mild.heatCLM_weak