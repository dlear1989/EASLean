import EASD.LowCutoffWeakDerivative
import PDE.DistributionTheory.TemperedDistribution.Sobolev.WeakDerivatives

open MeasureTheory SobolevSpace EAS.MixedSobolev TopologicalSpace
open scoped ENNReal SchwartzMap Distributions

namespace EAS.HomogeneousEmbedding
noncomputable section

/-- The converse tempered/weak bridge for bounded fields. Neither field is
required to be globally square integrable. -/
theorem bounded_complex_weak_of_tempered {n : ℕ} (α : List (Fin n))
    (u v : Lp ℂ ∞ (volume : Measure (Point n)))
    (h : LineDeriv.iteratedLineDerivOp
      (fun j : Fin α.length => EuclideanSpace.single (α.get j) (1 : ℝ))
      (u : 𝓢'(Point n, ℂ)) = (v : 𝓢'(Point n, ℂ))) :
    HasComplexWeakDerivativeOn Set.univ α u v := by
  have hp (φ : 𝓓((⊤ : Opens (Point n)), ℝ)) :
      ∫ x, u x * ((PDE.iteratedPartialDeriv α φ.toFun x : ℝ) : ℂ) =
        (-1 : ℂ) ^ α.length * ∫ x, v x * (φ x : ℂ) := by
    let ψ : 𝓢(Point n, ℂ) :=
      (φ.hasCompactSupport.comp_left (g := Complex.ofRealCLM) (by simp)).toSchwartzMap
        (Complex.ofRealCLM.contDiff.comp φ.contDiff)
    have hd : ⇑(LineDeriv.iteratedLineDerivOp
        (fun j : Fin α.length => EuclideanSpace.single (α.get j) (1 : ℝ)) ψ) =
        fun x => ((PDE.iteratedPartialDeriv α φ.toFun x : ℝ) : ℂ) := by
      rw [SchwartzMap.coe_iteratedLineDerivOp]
      exact PDE.iteratedPartialDeriv_ofReal α φ.toFun
    have he := congrArg (fun T : 𝓢'(Point n, ℂ) => T ψ) h
    rw [TemperedDistribution.iteratedLineDerivOp_apply_apply,
      Lp.toTemperedDistribution_apply, Lp.toTemperedDistribution_apply] at he
    have hs : (-1 : ℂ) ^ α.length * (-1 : ℂ) ^ α.length = 1 := by
      rw [← mul_pow]; simp
    have he' := congrArg (fun z : ℂ => (-1 : ℂ) ^ α.length * z) he
    simp only [smul_eq_mul, ← mul_assoc, hs, one_mul] at he'
    simp_rw [hd] at he'
    simpa [ψ, mul_comm] using he'
  have huv (φ : 𝓓((⊤ : Opens (Point n)), ℝ)) :
      (∫ x, (u x).re * PDE.iteratedPartialDeriv α φ.toFun x =
        (-1 : ℝ) ^ α.length * ∫ x, (v x).re * φ.toFun x) ∧
      (∫ x, (u x).im * PDE.iteratedPartialDeriv α φ.toFun x =
        (-1 : ℝ) ^ α.length * ∫ x, (v x).im * φ.toFun x) := by
    have hd : MemLp (PDE.iteratedPartialDeriv α φ.toFun) 1 volume :=
      (PDE.contDiff_top_iteratedPartialDeriv φ.contDiff α).continuous.memLp_of_hasCompactSupport
        (iteratedPartialDeriv_hasCompactSupport φ α)
    have ht : MemLp φ.toFun 1 volume :=
      φ.contDiff.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport
    have hl : Integrable (fun x => u x * ((PDE.iteratedPartialDeriv α φ.toFun x : ℝ) : ℂ)) volume :=
      (Lp.memLp u).integrable_mul hd.ofReal
    have hr : Integrable (fun x => v x * (φ x : ℂ)) volume :=
      (Lp.memLp v).integrable_mul ht.ofReal
    have he := hp φ
    rw [show (-1 : ℂ) ^ α.length = (((-1 : ℝ) ^ α.length : ℝ) : ℂ) by norm_cast] at he
    have hre := congrArg Complex.reCLM he
    have him := congrArg Complex.imCLM he
    rw [← Complex.real_smul, map_smul, ← Complex.reCLM.integral_comp_comm hl,
      ← Complex.reCLM.integral_comp_comm hr] at hre
    rw [← Complex.real_smul, map_smul, ← Complex.imCLM.integral_comp_comm hl,
      ← Complex.imCLM.integral_comp_comm hr] at him
    exact ⟨by simpa [Complex.mul_re, TestFunction.toFun_eq_coe] using hre,
      by simpa [Complex.mul_im, TestFunction.toFun_eq_coe] using him⟩
  have hu : MemLp (u : Point n → ℂ) ∞ (domainMeasure n Set.univ) := by
    simpa only [domainMeasure, Measure.restrict_univ] using Lp.memLp u
  have hv : MemLp (v : Point n → ℂ) ∞ (domainMeasure n Set.univ) := by
    simpa only [domainMeasure, Measure.restrict_univ] using Lp.memLp v
  exact ⟨⟨memLp_locallyIntegrableOn_domain hu.re le_top,
      memLp_locallyIntegrableOn_domain hv.re le_top, fun φ _ => by
        simpa only [domainMeasure, Measure.restrict_univ] using (huv φ).1⟩,
    ⟨memLp_locallyIntegrableOn_domain hu.im le_top,
      memLp_locallyIntegrableOn_domain hv.im le_top, fun φ _ => by
        simpa only [domainMeasure, Measure.restrict_univ] using (huv φ).2⟩⟩

/-- Low cutoff commutes with the bounded weak derivative, as an actual weak
relation in both real coordinates, not only an identity of distributions. -/
theorem lowCutoffClass_weak {n : ℕ} (χ : 𝓢(Point n, ℂ)) (i : Fin n)
    (u g : Lp ℂ ∞ (volume : Measure (Point n)))
    (h : SobolevSpace.VectorValued.HasWeakDerivativeOn ⊤ [i] u g) :
    HasComplexWeakDerivativeOn Set.univ [i] (lowCutoffClass χ u) (lowCutoffClass χ g) := by
  apply bounded_complex_weak_of_tempered
  simpa using lowCutoffClass_derivative χ i u g h

end
end EAS.HomogeneousEmbedding

#print axioms EAS.HomogeneousEmbedding.bounded_complex_weak_of_tempered
#print axioms EAS.HomogeneousEmbedding.lowCutoffClass_weak
