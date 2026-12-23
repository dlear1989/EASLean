import EASD.WeakTransportRemainder
import EASD.TransportTestProducts
import EASD.SmoothTransportTest

open MeasureTheory SobolevSpace SobolevSpace.GraphSpace SobolevSpace.Approximation
open scoped ENNReal

namespace EAS.HomogeneousInterpolation
noncomputable section

/-- The actual top weak derivative class selected by its ordered word. -/
def homogeneousTopWordCLM {n K : ℕ} (a : Fin K → Fin n) :
    EAS.MixedSobolev.VelocitySpace n K ℝ →L[ℝ] Lp ℝ 2 (volume : Measure (Point n)) :=
  (ContinuousLinearMap.proj a).comp
    ((ContinuousLinearMap.snd ℝ (Lp ℝ ∞ (volume : Measure (Point n)))
      ((Fin K → Fin n) → Lp ℝ 2 (volume : Measure (Point n)))).comp
        (EAS.MixedSobolev.graph n K ℝ).subtypeL)

/-- The distributional commutator tested against φ, using only bounded fields,
bounded first derivatives, and the L2 top derivative. -/
def weakTransportTestCLM {n k : ℕ} [NeZero n] (hk : (n : ℝ) < 2 * k)
    (a : Fin (k + 1) → Fin n) (j : Fin n) (φ : EAS.MixedSobolev.Test n) :
    EAS.MixedSobolev.VelocitySpace n (k + 1) ℝ →L[ℝ]
      EAS.MixedSobolev.VelocitySpace n (k + 1) ℝ →L[ℝ] ℝ := by
  let : NormedAddCommGroup (EAS.MixedSobolev.VelocitySpace n (k + 1) ℝ →L[ℝ] ℝ) := inferInstance
  let : NormedSpace ℝ (EAS.MixedSobolev.VelocitySpace n (k + 1) ℝ →L[ℝ] ℝ) := inferInstance
  exact ((-1 : ℝ) ^ (k + 1)) •
      (testedProductCLM ∞ ∞ ∞ (SobolevSpace.VectorValued.iteratedPartialDerivTest (List.ofFn a) φ)).bilinearComp
        (homogeneousBaseVolumeCLM (n := n) (k := k + 1)) (homogeneousGradientBaseCLM hk j) +
    (testedProductCLM ∞ 2 2 φ).bilinearComp
      (homogeneousGradientBaseCLM hk j) (homogeneousTopWordCLM a) +
    (testedProductCLM ∞ 2 2 (SobolevSpace.VectorValued.iteratedPartialDerivTest [j] φ)).bilinearComp
      (homogeneousBaseVolumeCLM (n := n) (k := k + 1)) (homogeneousTopWordCLM a)

theorem weakTransportTestCLM_continuous {n k : ℕ} [NeZero n] (hk : (n : ℝ) < 2 * k)
    (a : Fin (k + 1) → Fin n) (j : Fin n) (φ : EAS.MixedSobolev.Test n) :
    Continuous (fun p : EAS.MixedSobolev.VelocitySpace n (k + 1) ℝ ×
      EAS.MixedSobolev.VelocitySpace n (k + 1) ℝ => weakTransportTestCLM hk a j φ p.1 p.2) :=
  ((weakTransportTestCLM hk a j φ).continuous.comp continuous_fst).clm_apply continuous_snd

/-- A smooth representative has exactly the prescribed original top derivative. -/
theorem homogeneousTopWordCLM_smooth_ae {n K : ℕ} (a : Fin K → Fin n)
    (V : EAS.MixedSobolev.VelocitySpace n K ℝ) (g : Point n → ℝ)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hV : (V.val.1 : Point n → ℝ) =ᵐ[volume] g) :
    (homogeneousTopWordCLM a V : Point n → ℝ) =ᵐ[volume] PDE.iteratedPartialDeriv (List.ofFn a) g := by
  have hw : HasWeakDerivativeOn Set.univ (List.ofFn a) V.val.1
      (PDE.iteratedPartialDeriv (List.ofFn a) g) := by
    apply (hasWeakDerivativeOn_iteratedPartialDeriv hg (List.ofFn a)).congr_ae
    · simpa only [domainMeasure, Measure.restrict_univ] using hV.symm
    · exact Filter.EventuallyEq.rfl
  have hv := VectorValued.hasWeakDerivativeOn_real_iff.mp
    ((EAS.MixedSobolev.mem_graph_iff_weak V.val).mp V.property a)
  change (V.val.2 a : Point n → ℝ) =ᵐ[volume] PDE.iteratedPartialDeriv (List.ofFn a) g
  simpa only [domainMeasure, TopologicalSpace.Opens.coe_top, Measure.restrict_univ] using
    hv.unique_ae isOpen_univ hw

/-- Classical representatives satisfy exactly the bundled distributional identity. -/
theorem weakTransportRemainder_test_smooth {n k : ℕ} [NeZero n] (hk0 : 0 < k)
    (hk : (n : ℝ) < 2 * k) (a : Fin (k + 1) → Fin n) (j : Fin n)
    (U V : EAS.MixedSobolev.VelocitySpace n (k + 1) ℝ) (f g : Point n → ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hU : (U.val.1 : Point n → ℝ) =ᵐ[volume] f) (hV : (V.val.1 : Point n → ℝ) =ᵐ[volume] g)
    (φ : EAS.MixedSobolev.Test n) :
    EAS.MixedSobolev.testPairing 2 φ (weakTransportRemainder hk0 hk a j U V) =
      weakTransportTestCLM hk a j φ U V := by
  have hGU : (homogeneousGradientBaseCLM hk j U : Point n → ℝ) =ᵐ[volume] PDE.partialDeriv j f := by
    simpa only [homogeneousGradientCLM_base] using homogeneousGradientCLM_smooth_base_ae hk j U f hf hU
  have hGV : (homogeneousGradientBaseCLM hk j V : Point n → ℝ) =ᵐ[volume] PDE.partialDeriv j g := by
    simpa only [homogeneousGradientCLM_base] using homogeneousGradientCLM_smooth_base_ae hk j V g hg hV
  have hTop := homogeneousTopWordCLM_smooth_ae a V g hg hV
  have hL : EAS.MixedSobolev.testPairing 2 φ (weakTransportRemainder hk0 hk a j U V) =
      ∫ x, φ x * (PDE.iteratedPartialDeriv (List.ofFn a) (fun y => f y * PDE.partialDeriv j g y) x -
        f x * PDE.partialDeriv j (PDE.iteratedPartialDeriv (List.ofFn a) g) x) := by
    rw [EAS.MixedSobolev.testPairing_apply]
    apply integral_congr_ae
    filter_upwards [weakTransportRemainder_smooth_ae hk0 hk a j U V f g hf hg hU hV] with x hx
    simp only [smul_eq_mul, hx]
  change _ = (-1 : ℝ) ^ (k + 1) * testedProductCLM ∞ ∞ ∞
    (VectorValued.iteratedPartialDerivTest (List.ofFn a) φ) U.val.1 (homogeneousGradientBaseCLM hk j V) +
    testedProductCLM ∞ 2 2 φ (homogeneousGradientBaseCLM hk j U) (homogeneousTopWordCLM a V) +
    testedProductCLM ∞ 2 2 (VectorValued.iteratedPartialDerivTest [j] φ) U.val.1 (homogeneousTopWordCLM a V)
  rw [hL, testedProductCLM_apply_ae _ _ _ _ _ _ f _ hU hGV,
    testedProductCLM_apply_ae _ _ _ _ _ _ _ _ hGU hTop,
    testedProductCLM_apply_ae _ _ _ _ _ _ f _ hU hTop]
  simpa only [VectorValued.iteratedPartialDerivTest_apply, List.length_ofFn, PDE.iteratedPartialDeriv] using
    smooth_transport_test f g hf hg (List.ofFn a) j φ

end
end EAS.HomogeneousInterpolation

#print axioms EAS.HomogeneousInterpolation.weakTransportTestCLM_continuous
#print axioms EAS.HomogeneousInterpolation.homogeneousTopWordCLM_smooth_ae
#print axioms EAS.HomogeneousInterpolation.weakTransportRemainder_test_smooth
