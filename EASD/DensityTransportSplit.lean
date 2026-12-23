import EASD.DensityTransportClasses
import EASD.DensityFrequencySplit

open MeasureTheory FourierTransform SobolevSpace SobolevSpace.GraphSpace EAS.MixedSobolev
open EAS.HomogeneousInterpolation
open scoped ENNReal Sobolev SchwartzMap

namespace EAS.HomogeneousEmbedding
noncomputable section

/-- The split of the physical velocity also splits its ACTUAL weak gradient.
The derivative identity follows from uniqueness, rather than a new PDE assumption. -/
theorem density_transport_split_classes {n k : ℕ} [NeZero n] (hk : (n : ℝ) < 2 * k)
    (U : VelocitySpace n (k+2) ℝ) (L : W^{k+1,∞}(ℝ^n)) (H : W^{k+1,2}(ℝ^n))
    (f : Point n → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hL : baseRepresentative L =ᵐ[volume] f)
    (hsplit : (U.val.1 : Point n → ℝ) =ᵐ[volume] fun x => baseRepresentative L x + baseRepresentative H x)
    (j : Fin n) :
    U.val.1 = coefficientWordVolume [] L + sobolevBoundedBaseCLM (by push_cast; linarith) H ∧
    homogeneousGradientBaseCLM (by push_cast; linarith : (n : ℝ) < 2 * (k+1 : ℕ)) j U =
      coefficientWordVolume [j] L + sobolevGradientBaseCLM hk j H := by
  have hm : (n : ℝ) < 2 * (k+1 : ℕ) := by push_cast; linarith
  let b := coefficientWordVolume [] L
  let d := coefficientWordVolume [j] L
  let c := sobolevBoundedBaseCLM hm H
  let e := sobolevGradientBaseCLM hk j H
  have hb : (b : Point n → ℝ) =ᵐ[volume] f := by
    simpa only [PDE.iteratedPartialDeriv] using coefficientWordVolume_smooth_ae L f hf hL [] (by simp)
  have hd : (d : Point n → ℝ) =ᵐ[volume] PDE.partialDeriv j f := by
    simpa only [PDE.iteratedPartialDeriv] using coefficientWordVolume_smooth_ae L f hf hL [j] (by simp)
  have hbase : U.val.1 = b+c := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_add b c, hb, sobolevBoundedBaseCLM_ae hm H, hsplit, hL] with x hx hbx hcx hsx hlx
    rw [hx, Pi.add_apply, hbx, hcx, hsx, hlx]
  have hlow : HasWeakDerivativeOn Set.univ [j] b d := by
    have ht := hasWeakDerivativeOn_iteratedPartialDeriv (Ω := Set.univ) hf [j]
    apply ht.congr_ae
    · simpa only [domainMeasure, Measure.restrict_univ] using hb.symm
    · simpa only [domainMeasure, Measure.restrict_univ, PDE.iteratedPartialDeriv] using hd.symm
  have hh := sobolevGradientBaseCLM_weak hk H j
  have hadd := hasWeakDerivativeOn_add hlow hh
  have hbadd : ((b : Point n → ℝ) + c) =ᵐ[domainMeasure n Set.univ] U.val.1 := by
    simp only [domainMeasure, Measure.restrict_univ]
    filter_upwards [Lp.coeFn_add b c] with x hx
    rw [hbase]
    exact hx.symm
  have hdadd : ((d : Point n → ℝ) + e) =ᵐ[domainMeasure n Set.univ] (d+e : Lp ℝ ∞ volume) := by
    simp only [domainMeasure, Measure.restrict_univ]
    filter_upwards [Lp.coeFn_add d e] with x hx
    exact hx.symm
  refine ⟨hbase, ?_⟩
  apply Lp.ext
  simpa only [domainMeasure, Measure.restrict_univ] using
    (homogeneousGradientBaseCLM_weak hm j U).unique_ae isOpen_univ (hadd.congr_ae hbadd hdadd)

/-- Exact distributional decomposition of transport by the original velocity,
with the low and high expressions already verified independently. -/
theorem density_transport_test_split {n k : ℕ} [NeZero n] (hk : (n : ℝ) < 2 * k)
    (U : VelocitySpace n (k+2) ℝ) (L : W^{k+1,∞}(ℝ^n)) (H R : W^{k+1,2}(ℝ^n))
    (f : Point n → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hL : baseRepresentative L =ᵐ[volume] f)
    (hsplit : (U.val.1 : Point n → ℝ) =ᵐ[volume] fun x => baseRepresentative L x + baseRepresentative H x)
    (α : List (Fin n)) (j : Fin n) (φ : Test n) :
    densityTransportClasses U.val.1
        (homogeneousGradientBaseCLM (by push_cast; linarith : (n : ℝ) < 2 * (k+1 : ℕ)) j U) R α j φ =
      lowDensityTransportTest L R α j φ + highDensityTransportTest hk H R α j φ := by
  obtain ⟨hb, hd⟩ := density_transport_split_classes hk U L H f hf hL hsplit j
  rw [hb, hd, densityTransportClasses_add, lowDensityTransportTest_classes, highDensityTransportTest_classes]

end
end EAS.HomogeneousEmbedding

#print axioms EAS.HomogeneousEmbedding.density_transport_split_classes
#print axioms EAS.HomogeneousEmbedding.density_transport_test_split
