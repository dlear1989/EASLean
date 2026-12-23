import EASD.LowCutoffPositiveWords
import EASD.DensityHomogeneousBridge
import EASD.HomogeneousProductGraph
import PDE.Spaces.Sobolev.Calculus.Product.Holder

open MeasureTheory SobolevSpace SobolevSpace.GraphSpace EAS.MixedSobolev
open EAS.HomogeneousInterpolation
open scoped ENNReal Sobolev

namespace EAS.HomogeneousEmbedding
noncomputable section

/-- One cancelled transport term: a positive coefficient derivative times
an in-range derivative of the original density. -/
def lowDensityTransportTerm {n m : ℕ} (L : W^{m,∞}(ℝ^n)) (R : W^{m,2}(ℝ^n))
    (j : Fin n) (q : List (Fin n) × List (Fin n)) : Lp ℝ 2 (volume : Measure (Point n)) :=
  wholeSpaceL2Equiv (wordCoordinateCLM m q.1 L • wordCoordinateCLM m (q.2 ++ [j]) R)

/-- The finite L2 remainder for the low-frequency transport coefficient.
The zero coefficient derivative has already cancelled. -/
def lowDensityCommutator {n m : ℕ} (L : W^{m,∞}(ℝ^n)) (R : W^{m,2}(ℝ^n))
    (α : List (Fin n)) (j : Fin n) : Lp ℝ 2 (volume : Measure (Point n)) :=
  ((transportSplits α).map (fun q => lowDensityTransportTerm L R j q)).sum

/-- The low-frequency commutator is controlled solely by positive coefficient
derivative bounds and the full density Hm norm, for every order through m. -/
theorem lowDensityCommutator_bound {n m : ℕ} (L : W^{m,∞}(ℝ^n)) (R : W^{m,2}(ℝ^n))
    (A : ℝ) (hA : 0 ≤ A)
    (hL : ∀ β : List (Fin n), 0 < β.length → β.length ≤ m → ‖wordCoordinateCLM m β L‖ ≤ A)
    (α : List (Fin n)) (hα : α.length ≤ m) (j : Fin n) :
    ‖lowDensityCommutator L R α j‖ ≤ (2 : ℝ) ^ m * A * ‖R‖ := by
  have ht (q) (hq : q ∈ transportSplits α) : ‖lowDensityTransportTerm L R j q‖ ≤ A * ‖R‖ := by
    have hp := transportSplits_first_positive hq
    have hs := transportSplits_length hq
    change ‖wholeSpaceL2Equiv _‖ ≤ _
    rw [wholeSpaceL2Equiv.norm_map]
    calc
      _ ≤ ‖wordCoordinateCLM m q.1 L‖ * ‖wordCoordinateCLM m (q.2 ++ [j]) R‖ := Lp.norm_smul_le _ _
      _ ≤ A * ‖R‖ := mul_le_mul (hL q.1 hp (by omega))
        (norm_wordCoordinateCLM_le _ R) (norm_nonneg _) hA
  change ‖((transportSplits α).map (fun q => lowDensityTransportTerm L R j q)).sum‖ ≤ _
  apply (norm_list_sum_bound (transportSplits α) (fun q => lowDensityTransportTerm L R j q) _ ht).trans
  have hc : ((transportSplits α).length : ℝ) ≤ (2 : ℝ) ^ m := by
    have h := (transportSplits_card_le α).trans (Nat.pow_le_pow_right (by norm_num) hα)
    exact_mod_cast h
  calc
    _ ≤ (2 : ℝ) ^ m * (A * ‖R‖) := mul_le_mul_of_nonneg_right hc (mul_nonneg hA (norm_nonneg R))
    _ = _ := by ring

/-- Word coordinates of any graph with a smooth base are the classical
word derivatives, without compact support of that base. -/
theorem wordCoordinate_smooth_ae {n m : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (R : W^{m,p}(ℝ^n)) (f : Point n → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hb : baseRepresentative R =ᵐ[volume] f) (α : List (Fin n)) (hα : α.length ≤ m) :
    (wordCoordinateCLM m α R : Point n → ℝ) =ᵐ[volume] PDE.iteratedPartialDeriv α f := by
  rw [wordCoordinateCLM_of_le α hα]
  have hw := (hasWeakDerivativeOn_iteratedPartialDeriv (Ω := Set.univ) hf α).congr_ae
    (by simpa only [domainMeasure, Measure.restrict_univ] using hb.symm) Filter.EventuallyEq.rfl
  simpa only [domainMeasure, Measure.restrict_univ, wkpCoordinateCLM_apply] using
    (R.property.hasWeakDerivativeOn_list α hα).unique_ae isOpen_univ hw

/-- For smooth density representatives the constructed low remainder is
exactly the classical commutator, at every derivative order through m. -/
theorem lowDensityCommutator_smooth_ae {n m : ℕ}
    (L : W^{m,∞}(ℝ^n)) (R : W^{m,2}(ℝ^n))
    (f g : Point n → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hL : baseRepresentative L =ᵐ[volume] f) (hR : baseRepresentative R =ᵐ[volume] g)
    (α : List (Fin n)) (hα : α.length ≤ m) (j : Fin n) :
    (lowDensityCommutator L R α j : Point n → ℝ) =ᵐ[volume] fun x =>
      PDE.iteratedPartialDeriv α (fun y => f y * PDE.partialDeriv j g y) x -
        f x * PDE.partialDeriv j (PDE.iteratedPartialDeriv α g) x := by
  have ht (q) (hq : q ∈ transportSplits α) :
      (lowDensityTransportTerm L R j q : Point n → ℝ) =ᵐ[volume] fun x =>
        PDE.iteratedPartialDeriv q.1 f x * PDE.iteratedPartialDeriv q.2 (PDE.partialDeriv j g) x := by
    have hp := transportSplits_first_positive hq
    have hs := transportSplits_length hq
    have hq1 : q.1.length ≤ m := by omega
    have hq2 : (q.2 ++ [j]).length ≤ m := by simp only [List.length_append, List.length_singleton]; omega
    have hmul := Lp.coeFn_lpSMul (r := 2) (wordCoordinateCLM m q.1 L) (wordCoordinateCLM m (q.2 ++ [j]) R)
    simp only [domainMeasure, Measure.restrict_univ] at hmul
    filter_upwards [wholeSpaceL2Equiv_ae (wordCoordinateCLM m q.1 L • wordCoordinateCLM m (q.2 ++ [j]) R),
      hmul, wordCoordinate_smooth_ae L f hf hL q.1 hq1,
      wordCoordinate_smooth_ae R g hg hR (q.2 ++ [j]) hq2] with x he hx hfx hgx
    change wholeSpaceL2Equiv _ x = _
    rw [he, hx, smul_eq_mul, Pi.mul_apply, hfx, hgx, PDE.iteratedPartialDeriv_append_single]
  have hsum := lp_list_sum_ae (transportSplits α) (fun q => lowDensityTransportTerm L R j q)
    (fun q x => PDE.iteratedPartialDeriv q.1 f x * PDE.iteratedPartialDeriv q.2 (PDE.partialDeriv j g) x) ht
  exact hsum.trans (Filter.EventuallyEq.of_eq
    (funext (smooth_transport_commutator_expansion α j f g hf hg)).symm)

end
end EAS.HomogeneousEmbedding

#print axioms EAS.HomogeneousEmbedding.lowDensityCommutator_bound
#print axioms EAS.HomogeneousEmbedding.wordCoordinate_smooth_ae
#print axioms EAS.HomogeneousEmbedding.lowDensityCommutator_smooth_ae
