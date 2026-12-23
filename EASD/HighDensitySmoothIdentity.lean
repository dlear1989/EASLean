import EASD.HighDensityAllOrders

open MeasureTheory SobolevSpace SobolevSpace.GraphSpace EAS.MixedSobolev
open EAS.HomogeneousInterpolation
open scoped ENNReal Sobolev

namespace EAS.HomogeneousEmbedding
noncomputable section

/-- The reduced homogeneous graph of a Sobolev gradient has the correct
classical base whenever the original data have a smooth representative. -/
theorem sobolevGradientHomogeneousCLM_smooth_ae {n k s : ℕ} [NeZero n]
    (hk : (n : ℝ) < 2 * k) (hs : s ≤ k) (i : Fin n) (R : W^{k+1,2}(ℝ^n))
    (g : Point n → ℝ) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hR : baseRepresentative R =ᵐ[volume] g) :
    ((sobolevGradientHomogeneousCLM hk hs i R).val.1 : Point n → ℝ) =ᵐ[volume] PDE.partialDeriv i g := by
  have hp : HasWeakDerivativeOn Set.univ [i] (baseRepresentative R)
      (baseRepresentative (partialDerivCLM i R)) := by
    rw [baseRepresentative_partialDerivCLM]
    exact R.property.hasWeakDerivativeOn_first (Nat.succ_pos k) i
  have hc := (hasWeakDerivativeOn_iteratedPartialDeriv (Ω := Set.univ) hg [i]).congr_ae
    (by simpa only [domainMeasure, Measure.restrict_univ] using hR.symm) Filter.EventuallyEq.rfl
  have he : baseRepresentative (partialDerivCLM i R) =ᵐ[volume] PDE.partialDeriv i g := by
    simpa only [domainMeasure, Measure.restrict_univ, PDE.iteratedPartialDeriv] using hp.unique_ae isOpen_univ hc
  change (sobolevBoundedBaseCLM hk (partialDerivCLM i R) : Point n → ℝ) =ᵐ[volume] _
  exact (sobolevBoundedBaseCLM_ae hk _).trans he

/-- All high-frequency derivative orders agree with the classical commutator
on smooth representatives, not only the highest order. -/
theorem highDensityWord_smooth_ae {n k s : ℕ} [NeZero n]
    (hk : (n : ℝ) < 2 * k) (hs0 : 0 < s) (hs : s ≤ k)
    (H R : W^{k+1,2}(ℝ^n)) (f g : Point n → ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hH : baseRepresentative H =ᵐ[volume] f) (hR : baseRepresentative R =ᵐ[volume] g)
    (α : List (Fin n)) (hα : α.length = s + 1) (j : Fin n) :
    (highDensityWord hk hs0 hs α j H R : Point n → ℝ) =ᵐ[volume] fun x =>
      PDE.iteratedPartialDeriv α (fun y => f y * PDE.partialDeriv j g y) x -
        f x * PDE.partialDeriv j (PDE.iteratedPartialDeriv α g) x := by
  have ht (q) (hq : q ∈ transportSplits α) :
      (highDensitySplit hk hs0 hs j q H R : Point n → ℝ) =ᵐ[volume] fun x =>
        PDE.iteratedPartialDeriv q.1 f x * PDE.iteratedPartialDeriv q.2 (PDE.partialDeriv j g) x := by
    have hp := transportSplits_first_positive hq
    have hl := transportSplits_length hq
    rcases q with ⟨β, γ⟩
    cases β with
    | nil => simp at hp
    | cons i β =>
      have he := homogeneousLeibnizTermCLM_smooth_ae hs0 β γ (by simp only [List.length_cons] at hl; omega)
        (sobolevGradientHomogeneousCLM hk hs i H) (sobolevGradientHomogeneousCLM hk hs j R)
        (PDE.partialDeriv i f) (PDE.partialDeriv j g)
        (PDE.contDiff_top_iteratedPartialDeriv hf [i]) (PDE.contDiff_top_iteratedPartialDeriv hg [j])
        (sobolevGradientHomogeneousCLM_smooth_ae hk hs i H f hf hH)
        (sobolevGradientHomogeneousCLM_smooth_ae hk hs j R g hg hR)
      simpa only [highDensitySplit, smooth_gradient_word_eq f hf i β] using he
  have hsum := lp_list_sum_ae (transportSplits α) (fun q => highDensitySplit hk hs0 hs j q H R)
    (fun q x => PDE.iteratedPartialDeriv q.1 f x * PDE.iteratedPartialDeriv q.2 (PDE.partialDeriv j g) x) ht
  exact hsum.trans (Filter.EventuallyEq.of_eq
    (funext (smooth_transport_commutator_expansion α j f g hf hg)).symm)

end
end EAS.HomogeneousEmbedding

#print axioms EAS.HomogeneousEmbedding.sobolevGradientHomogeneousCLM_smooth_ae
#print axioms EAS.HomogeneousEmbedding.highDensityWord_smooth_ae
