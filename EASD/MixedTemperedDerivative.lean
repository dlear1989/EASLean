/- Adapted from PDEAtlas's complex weak-derivative and tempered-derivative bridges.
The mixed exponents here avoid imposing an L² norm on the bounded velocity. -/
import PDE.DistributionTheory.TemperedDistribution.Sobolev.WeakDerivatives
import PDE.DistributionTheory.TemperedDistribution.Fourier.Derivatives
import PDE.Spaces.Sobolev.Approximation.VectorValued.ClassicalDerivatives

open MeasureTheory Set TopologicalSpace LineDeriv PDE FourierTransform
open scoped ENNReal SchwartzMap Distributions

namespace EAS.HomogeneousEmbedding

/-- Complex tests in integration by parts need only the local integrability
already included in the weak derivative, not global square integrability. -/
theorem complex_test_identity {n : ℕ} {α : List (Fin n)}
    {f g : EuclideanSpace ℝ (Fin n) → ℂ}
    (h : SobolevSpace.VectorValued.HasWeakDerivativeOn ⊤ α f g)
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℂ)) :
    (∫ x, f x * iteratedPartialDeriv α φ.toFun x) =
      (-1 : ℂ) ^ α.length * ∫ x, g x * φ x := by
  have hc : SobolevSpace.HasComplexWeakDerivativeOn univ α f g := by
    constructor
    · exact SobolevSpace.VectorValued.hasWeakDerivativeOn_real_iff.mp (h.map Complex.reCLM)
    · exact SobolevSpace.VectorValued.hasWeakDerivativeOn_real_iff.mp (h.map Complex.imCLM)
  let φr := TestFunction.postcompCLM Complex.reCLM φ
  let φi := TestFunction.postcompCLM Complex.imCLM φ
  have hr := hc.integral_identity φr (subset_univ _)
  have hi := hc.integral_identity φi (subset_univ _)
  simp only [SobolevSpace.domainMeasure, Measure.restrict_univ] at hr hi
  have hdr := Complex.reCLM.iteratedPartialDeriv_comp (k := α.length)
    (φ.contDiff.of_le (by simp)) α le_rfl
  have hdi := Complex.imCLM.iteratedPartialDeriv_comp (k := α.length)
    (φ.contDiff.of_le (by simp)) α le_rfl
  change iteratedPartialDeriv α φr.toFun =
    (fun x => (iteratedPartialDeriv α φ.toFun x).re) at hdr
  change iteratedPartialDeriv α φi.toFun =
    (fun x => (iteratedPartialDeriv α φ.toFun x).im) at hdi
  have expand (v q : EuclideanSpace ℝ (Fin n) → ℂ)
      (hr : Integrable (fun x => v x * ((q x).re : ℂ)))
      (hi : Integrable (fun x => v x * ((q x).im : ℂ))) :
      (∫ x, v x * q x) = (∫ x, v x * ((q x).re : ℂ)) +
        Complex.I * ∫ x, v x * ((q x).im : ℂ) := by
    rw [← integral_const_mul, ← integral_add hr (hi.const_mul Complex.I)]
    apply integral_congr_ae
    filter_upwards [] with x
    conv_lhs => rw [← Complex.re_add_im (q x)]
    ring
  have hintD (ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ)) :
      Integrable (fun x => f x * ((iteratedPartialDeriv α ψ.toFun x : ℝ) : ℂ)) := by
    simpa only [SobolevSpace.domainMeasure, Opens.coe_top, Measure.restrict_univ,
      Complex.real_smul, mul_comm] using h.integrable_smul_iteratedPartialDeriv ψ
  have hintT (ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ)) :
      Integrable (fun x => g x * (ψ x : ℂ)) := by
    simpa only [SobolevSpace.domainMeasure, Opens.coe_top, Measure.restrict_univ,
      Complex.real_smul, mul_comm] using h.integrable_smul_testFunction ψ
  have hfr := hintD φr
  have hfi := hintD φi
  rw [hdr] at hfr hr
  rw [hdi] at hfi hi
  have hright := expand g φ.toFun (hintT φr) (hintT φi)
  simp only [TestFunction.toFun_eq_coe] at hright
  rw [expand f (iteratedPartialDeriv α φ.toFun) hfr hfi, hright, hr, hi]
  change _ = (-1 : ℂ) ^ α.length *
    ((∫ x, g x * (φr x : ℂ)) + Complex.I * ∫ x, g x * (φi x : ℂ))
  ring

/-- Weak derivatives with distinct Lp exponents still give the true tempered
identity. In particular p=∞ and q=2 are allowed. -/
theorem tempered_derivative_of_weak {n : ℕ} {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (α : List (Fin n))
    (u : Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (v : Lp ℂ q (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (h : SobolevSpace.VectorValued.HasWeakDerivativeOn ⊤ α u v) :
    ∂^{fun j : Fin α.length => EuclideanSpace.single (α.get j) (1 : ℝ)}
      (u : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) =
        (v : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) := by
  let m := fun j : Fin α.length => EuclideanSpace.single (α.get j) (1 : ℝ)
  have hsign : (-1 : ℂ) ^ α.length * (-1 : ℂ) ^ α.length = 1 := by
    rw [← mul_pow]
    simp
  have hcompact : Set.EqOn
      (fun φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) => (∂^{m} (u : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ))) φ)
      (v : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ))
      {φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) | HasCompactSupport (φ : EuclideanSpace ℝ (Fin n) → ℂ)} := by
    intro φ hφ
    let ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℂ) :=
      ⟨φ, φ.smooth ⊤, hφ, subset_univ _⟩
    have hp : (u : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) (∂^{m} φ) =
        (-1 : ℂ) ^ α.length * (v : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) φ := by
      rw [Lp.toTemperedDistribution_apply, Lp.toTemperedDistribution_apply]
      have hd := SchwartzMap.coe_iteratedLineDerivOp α φ
      change ⇑(∂^{m} φ) = iteratedPartialDeriv α (φ : EuclideanSpace ℝ (Fin n) → ℂ) at hd
      simp_rw [hd]
      simpa [ψ, smul_eq_mul, mul_comm] using complex_test_identity h ψ
    change (∂^{m} (u : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ))) φ = (v : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) φ
    rw [TemperedDistribution.iteratedLineDerivOp_apply_apply, hp]
    change (-1 : ℂ) ^ α.length * ((-1 : ℂ) ^ α.length * (v : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) φ) = _
    rw [← mul_assoc, hsign, one_mul]
  have heq := Continuous.ext_on SchwartzMap.dense_hasCompactSupport
    (∂^{m} (u : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ))).continuous (v : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)).continuous hcompact
  ext φ
  exact congrFun heq φ

/-- The Fourier multiplier identity for a bounded velocity and an L² derivative,
without assuming that the velocity has an L² Fourier transform. -/
theorem fourier_weak_derivative_mixed {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (α : List (Fin n))
    (u : Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (v : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (h : SobolevSpace.VectorValued.HasWeakDerivativeOn ⊤ α u v) :
    TemperedDistribution.smulLeftCLM ℂ
      (fun ξ => ∏ j : Fin α.length,
        (2 * Real.pi * Complex.I) * (ξ (α.get j) : ℂ))
      (𝓕 (u : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ))) =
        ((𝓕 v : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) := by
  have hd := congrArg (fun T : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ) => 𝓕 T)
    (tempered_derivative_of_weak α u v h)
  rw [TemperedDistribution.fourier_iteratedLineDerivOp_eq,
    Lp.fourier_toTemperedDistribution_eq] at hd
  simpa [EuclideanSpace.inner_single_right] using hd

end EAS.HomogeneousEmbedding

#print axioms EAS.HomogeneousEmbedding.complex_test_identity
#print axioms EAS.HomogeneousEmbedding.tempered_derivative_of_weak
#print axioms EAS.HomogeneousEmbedding.fourier_weak_derivative_mixed
