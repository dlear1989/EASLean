import GeneralHigh
open MeasureTheory FourierTransform SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal Convolution SchwartzMap
namespace EAS.HomogeneousEmbedding
noncomputable section
def imagLowCutoff {n : ℕ} (χ : 𝓢(Point n, ℂ))
    (u : Lp ℂ ∞ (volume : Measure (Point n))) : Point n → ℝ :=
  fun x => (((𝓕⁻ χ : 𝓢(Point n, ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] u) x).im

theorem imagLowCutoff_smooth {n : ℕ} (χ : 𝓢(Point n, ℂ))
    (u : Lp ℂ ∞ (volume : Measure (Point n))) :
    ContDiff ℝ (⊤ : ℕ∞) (imagLowCutoff χ u) :=
  Complex.imCLM.contDiff.comp (SchwartzMap.contDiff_convolution
    (ContinuousLinearMap.mul ℝ ℂ) (𝓕⁻ χ)
    (PDE.integrable_polynomialWeight_smul_of_memLp le_top (Lp.memLp u)))

/-- The classical derivative of the smooth imaginary cutoff equals the physical
cutoff applied to the original bounded weak derivative, everywhere. -/
theorem imagLowCutoff_partial {n : ℕ} (χ : 𝓢(Point n, ℂ)) (i : Fin n)
    (u g : Lp ℂ ∞ (volume : Measure (Point n)))
    (h : SobolevSpace.VectorValued.HasWeakDerivativeOn ⊤ [i] u g) :
    PDE.partialDeriv i (imagLowCutoff χ u) = imagLowCutoff χ g := by
  have hw := (lowCutoffClass_weak χ i u g h).2
  have heq (v : Lp ℂ ∞ (volume : Measure (Point n))) :
      (fun x => (lowCutoffClass χ v x).im) =ᵐ[domainMeasure n Set.univ] imagLowCutoff χ v := by
    rw [domainMeasure, Measure.restrict_univ]
    filter_upwards [lowCutoffClass_ae χ v] with x hx
    exact congrArg Complex.im hx
  have hb := heq u
  have hg := heq g
  have hc := hasWeakDerivativeOn_iteratedPartialDeriv (Ω := Set.univ) (imagLowCutoff_smooth χ u) [i]
  have he : PDE.partialDeriv i (imagLowCutoff χ u) =ᵐ[volume] imagLowCutoff χ g := by
    simpa only [domainMeasure, Measure.restrict_univ, PDE.iteratedPartialDeriv] using
      hc.unique_ae isOpen_univ (hw.congr_ae hb hg)
  exact Measure.eq_of_ae_eq he
    (PDE.contDiff_top_iteratedPartialDeriv (imagLowCutoff_smooth χ u) [i]).continuous
    (imagLowCutoff_smooth χ g).continuous

variable {n : ℕ}

def lowC (χ : 𝓢(Point n, ℂ)) (u : Lp ℂ ∞ (volume : Measure (Point n))) :=
  (𝓕⁻ χ : 𝓢(Point n, ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] u

theorem lowC_smooth (χ : 𝓢(Point n, ℂ)) (u : Lp ℂ ∞ (volume : Measure (Point n))) :
    ContDiff ℝ (⊤ : ℕ∞) (lowC χ u) :=
  SchwartzMap.contDiff_convolution (ContinuousLinearMap.mul ℝ ℂ) (𝓕⁻ χ)
    (PDE.integrable_polynomialWeight_smul_of_memLp le_top (Lp.memLp u))

theorem lowC_partial (χ : 𝓢(Point n, ℂ)) (i : Fin n)
    (u g : Lp ℂ ∞ (volume : Measure (Point n)))
    (h : SobolevSpace.VectorValued.HasWeakDerivativeOn ⊤ [i] u g) :
    PDE.partialDeriv i (lowC χ u) = lowC χ g := by
  funext x
  have hd := (lowC_smooth χ u).differentiable (by simp) x
  have e (l : ℂ →L[ℝ] ℝ) :
      l (PDE.partialDeriv i (lowC χ u) x) = PDE.partialDeriv i (l ∘ lowC χ u) x := by
    unfold PDE.partialDeriv
    rw [(l.hasFDerivAt.comp x hd.hasFDerivAt).fderiv]
    rfl
  apply Complex.ext
  · exact (e Complex.reCLM).trans (congrFun (realLowCutoff_partial χ i u g h) x)
  · exact (e Complex.imCLM).trans (congrFun (imagLowCutoff_partial χ i u g h) x)

theorem lowC_words (χ : 𝓢(Point n, ℂ)) (m : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (u : Lp ℂ ∞ (volume : Measure (Point n))) (a : List (Fin n)),
    a.length = m → ∀ x, ‖PDE.iteratedPartialDeriv a (lowC χ u) x‖ ≤ B * ‖u‖ := by
  obtain ⟨B,hB,h⟩ := schwartz_convolution_derivative_operator_bound m
    (ContinuousLinearMap.mul ℝ ℂ) (𝓕⁻ χ)
  refine ⟨B,hB,fun u a ha x => ?_⟩
  apply (PDE.norm_iteratedPartialDeriv_le_norm_iteratedFDeriv a
    ((lowC_smooth χ u).contDiffAt.of_le (by simp))).trans
  rw [ha]
  exact h u x

theorem lowC_gradient (χ : 𝓢(Point n, ℂ)) (m : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (u : Lp ℂ ∞ (volume : Measure (Point n)))
      (g : Fin n → Lp ℂ ∞ (volume : Measure (Point n))),
      (∀ i, SobolevSpace.VectorValued.HasWeakDerivativeOn ⊤ [i] u (g i)) →
      ∀ a : List (Fin n), a.length = m+1 → ∀ x,
        ‖PDE.iteratedPartialDeriv a (lowC χ u) x‖ ≤ B * ∑ i, ‖g i‖ := by
  obtain ⟨B,hB,h⟩ := lowC_words χ m
  refine ⟨B,hB,fun u g hg a ha x => ?_⟩
  cases a using List.reverseRecOn with
  | nil => simp at ha
  | append_singleton b i =>
    rw [PDE.iteratedPartialDeriv_append_single,lowC_partial χ i u (g i) (hg i)]
    exact (h (g i) b (by simpa using ha) x).trans
      (mul_le_mul_of_nonneg_left (Finset.single_le_sum (s:=Finset.univ)
        (fun j _ => norm_nonneg (g j)) (Finset.mem_univ i)) hB)

end
end EAS.HomogeneousEmbedding
#print axioms EAS.HomogeneousEmbedding.lowC_words
#print axioms EAS.HomogeneousEmbedding.lowC_gradient

