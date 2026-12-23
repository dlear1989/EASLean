import EASD.HomogeneousDerivativeApproximation
import EASD.SmoothHomogeneousProduct

open MeasureTheory SobolevSpace SobolevSpace.GraphSpace SobolevSpace.GagliardoNirenberg
open scoped ENNReal

namespace EAS.HomogeneousInterpolation
noncomputable section

/-- Canonical continuous weak derivative in its sharp homogeneous exponent. -/
def derivativeWordCLM {n k : ℕ} [NeZero n] (hk : 0 < k)
    (α : List (Fin n)) (hα : α.length ≤ k) [Fact (1 ≤ derivativeExponent k α.length)] :
    EAS.MixedSobolev.VelocitySpace n k ℝ →L[ℝ]
      Lp ℝ (derivativeExponent k α.length) (volume : Measure (Point n)) :=
  Classical.choose (exists_homogeneous_derivative_CLM (n := n) hk α hα)

theorem derivativeWordCLM_weak {n k : ℕ} [NeZero n] (hk : 0 < k)
    (α : List (Fin n)) (hα : α.length ≤ k) [Fact (1 ≤ derivativeExponent k α.length)]
    (U : EAS.MixedSobolev.VelocitySpace n k ℝ) :
    HasWeakDerivativeOn Set.univ α U.val.1 (derivativeWordCLM hk α hα U) :=
  Classical.choose_spec (exists_homogeneous_derivative_CLM (n := n) hk α hα) U

theorem derivativeWordCLM_smooth_ae {n k : ℕ} [NeZero n] (hk : 0 < k)
    (α : List (Fin n)) (hα : α.length ≤ k) [Fact (1 ≤ derivativeExponent k α.length)]
    (U : EAS.MixedSobolev.VelocitySpace n k ℝ) (f : Point n → ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hU : (U.val.1 : Point n → ℝ) =ᵐ[volume] f) :
    (derivativeWordCLM hk α hα U : Point n → ℝ) =ᵐ[volume] PDE.iteratedPartialDeriv α f := by
  have hw : HasWeakDerivativeOn Set.univ α U.val.1 (PDE.iteratedPartialDeriv α f) := by
    apply (hasWeakDerivativeOn_iteratedPartialDeriv hf α).congr_ae
    · simpa only [domainMeasure, Measure.restrict_univ] using hU.symm
    · exact Filter.EventuallyEq.rfl
  simpa only [domainMeasure, Measure.restrict_univ] using
    (derivativeWordCLM_weak hk α hα U).unique_ae isOpen_univ hw

/-- Each complementary Leibniz term is a continuous bilinear L2-valued map.
The zero branch only totalizes words whose orders do not add to k. -/
def homogeneousLeibnizTermCLM {n k : ℕ} [NeZero n] (hk : 0 < k)
    (β γ : List (Fin n)) :
    EAS.MixedSobolev.VelocitySpace n k ℝ →L[ℝ]
      EAS.MixedSobolev.VelocitySpace n k ℝ →L[ℝ] Lp ℝ 2 (volume : Measure (Point n)) :=
  if hs : β.length + γ.length = k then by
    have hb : β.length ≤ k := by omega
    have hg : γ.length ≤ k := by omega
    let : Fact (1 ≤ derivativeExponent k β.length) :=
      ⟨(by norm_num : (1 : ℝ≥0∞) ≤ 2).trans (two_le_derivativeExponent hb)⟩
    let : Fact (1 ≤ derivativeExponent k γ.length) :=
      ⟨(by norm_num : (1 : ℝ≥0∞) ≤ 2).trans (two_le_derivativeExponent hg)⟩
    let : ENNReal.HolderTriple (derivativeExponent k β.length) (derivativeExponent k γ.length) 2 := by
      have he : γ.length = k - β.length := by omega
      rw [he]
      exact complementary_derivative_exponents hk hb
    exact ((ContinuousLinearMap.mul ℝ ℝ).holderL volume
      (derivativeExponent k β.length) (derivativeExponent k γ.length) 2).bilinearComp
      (derivativeWordCLM hk β hb) (derivativeWordCLM hk γ hg)
  else 0

/-- The bilinear term agrees with the actual smooth derivatives. -/
theorem homogeneousLeibnizTermCLM_smooth_ae {n k : ℕ} [NeZero n] (hk : 0 < k)
    (β γ : List (Fin n)) (hs : β.length + γ.length = k)
    (U V : EAS.MixedSobolev.VelocitySpace n k ℝ) (f g : Point n → ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hU : (U.val.1 : Point n → ℝ) =ᵐ[volume] f) (hV : (V.val.1 : Point n → ℝ) =ᵐ[volume] g) :
    (homogeneousLeibnizTermCLM hk β γ U V : Point n → ℝ) =ᵐ[volume]
      fun x => PDE.iteratedPartialDeriv β f x * PDE.iteratedPartialDeriv γ g x := by
  have hb : β.length ≤ k := by omega
  have hc : γ.length ≤ k := by omega
  let : Fact (1 ≤ derivativeExponent k β.length) :=
    ⟨(by norm_num : (1 : ℝ≥0∞) ≤ 2).trans (two_le_derivativeExponent hb)⟩
  let : Fact (1 ≤ derivativeExponent k γ.length) :=
    ⟨(by norm_num : (1 : ℝ≥0∞) ≤ 2).trans (two_le_derivativeExponent hc)⟩
  let : ENNReal.HolderTriple (derivativeExponent k β.length) (derivativeExponent k γ.length) 2 := by
    have he : γ.length = k - β.length := by omega
    rw [he]
    exact complementary_derivative_exponents hk hb
  unfold homogeneousLeibnizTermCLM
  rw [dite_eq_left hs]
  change ((ContinuousLinearMap.mul ℝ ℝ).holder 2
    (derivativeWordCLM hk β hb U) (derivativeWordCLM hk γ hc V) : Point n → ℝ) =ᵐ[volume] _
  filter_upwards [(ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := 2)
    (derivativeWordCLM hk β hb U) (derivativeWordCLM hk γ hc V),
    derivativeWordCLM_smooth_ae hk β hb U f hf hU,
    derivativeWordCLM_smooth_ae hk γ hc V g hg hV] with x hx hfx hgx
  change _ = derivativeWordCLM hk β hb U x * derivativeWordCLM hk γ hc V x at hx
  rw [hfx, hgx] at hx
  exact hx

/-- Joint continuity is available before taking the weak Leibniz limit. -/
theorem homogeneousLeibnizTermCLM_continuous {n k : ℕ} [NeZero n] (hk : 0 < k)
    (β γ : List (Fin n)) : Continuous (fun p :
      EAS.MixedSobolev.VelocitySpace n k ℝ × EAS.MixedSobolev.VelocitySpace n k ℝ =>
        homogeneousLeibnizTermCLM hk β γ p.1 p.2) :=
  ((homogeneousLeibnizTermCLM hk β γ).continuous.comp continuous_fst).clm_apply continuous_snd

end
end EAS.HomogeneousInterpolation

#print axioms EAS.HomogeneousInterpolation.derivativeWordCLM_weak
#print axioms EAS.HomogeneousInterpolation.derivativeWordCLM_smooth_ae
#print axioms EAS.HomogeneousInterpolation.homogeneousLeibnizTermCLM_smooth_ae
#print axioms EAS.HomogeneousInterpolation.homogeneousLeibnizTermCLM_continuous
