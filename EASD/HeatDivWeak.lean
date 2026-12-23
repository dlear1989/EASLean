import EASD.HeatVelocityGraph
open MeasureTheory EAS.MixedSobolev HeatEquation HeatEquation.WholeSpace Filter
open SobolevSpace.VectorValued PDE
open scoped ENNReal Convolution
namespace EAS.Mild
noncomputable section
variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {t : ℝ}

variable {α : List (Fin n)}

theorem smooth_weak_eq [CompleteSpace F] {f g : Point n → F}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : Continuous g) (hw : HasWeakDerivativeOn ⊤ α f g) :
    iteratedPartialDeriv α f = g := by
  apply Measure.eq_of_ae_eq (μ := volume) _ (contDiff_top_iteratedPartialDeriv hf α).continuous hg
  simpa only [SobolevSpace.domainMeasure, TopologicalSpace.Opens.coe_top, Measure.restrict_univ]
    using (hasWeakDerivativeOn_iteratedPartialDeriv hf α).ae_eq hw

theorem smooth_div_component {f g : Point n → Point n}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hw : HasWeakDerivativeOn ⊤ α f g) (i : Fin n) :
    HasWeakDerivativeOn ⊤ α (fun x => partialDeriv i f x i) (fun x => partialDeriv i g x i) := by
  let L : Point n →L[ℝ] ℝ := EuclideanSpace.proj i
  have hh := smooth_weak_eq (L.contDiff.comp hf) (L.continuous.comp hg.continuous) (hw.map L)
  have he : iteratedPartialDeriv α (partialDeriv i (L ∘ f)) = partialDeriv i (L ∘ g) := by
    rw [EAS.HomogeneousInterpolation.smooth_gradient_word_eq _ (L.contDiff.comp hf)]
    exact congrArg (partialDeriv i) hh
  have hd := hasWeakDerivativeOn_iteratedPartialDeriv (Ω := ⊤)
    (contDiff_top_iteratedPartialDeriv (L.contDiff.comp hf) [i]) α
  change HasWeakDerivativeOn ⊤ α (partialDeriv i (L ∘ f)) _ at hd
  change HasWeakDerivativeOn ⊤ α _ (iteratedPartialDeriv α (partialDeriv i (L ∘ f))) at hd
  rw [he] at hd
  change HasWeakDerivativeOn ⊤ α (iteratedPartialDeriv [i] (L ∘ f))
    (iteratedPartialDeriv [i] (L ∘ g)) at hd
  rw [L.iteratedPartialDeriv_comp (hf.of_le (by simp)) [i] le_rfl,
    L.iteratedPartialDeriv_comp (hg.of_le (by simp)) [i] le_rfl] at hd
  exact hd

theorem smooth_div_weak {f g : Point n → Point n}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hw : HasWeakDerivativeOn ⊤ α f g) (s : Finset (Fin n)) :
    HasWeakDerivativeOn ⊤ α (fun x => ∑ i ∈ s, partialDeriv i f x i)
      (fun x => ∑ i ∈ s, partialDeriv i g x i) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact (hw.map (0 : Point n →L[ℝ] ℝ))
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (smooth_div_component hf hg hw i).add ih

end
end EAS.Mild
#print axioms EAS.Mild.smooth_weak_eq
#print axioms EAS.Mild.smooth_div_component
#print axioms EAS.Mild.smooth_div_weak