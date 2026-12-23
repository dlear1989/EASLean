import EASD.HomogeneousInterpolationEndpoints
import PDE.Spaces.Sobolev.Calculus.Product.ClassicalLeibniz

open MeasureTheory SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal

namespace EAS.HomogeneousInterpolation
noncomputable section

/-- A list sum retains multiplicities, as required by the ordered Leibniz rule. -/
theorem list_sum_L2_bound {n : ℕ} {ι : Type*} (L : List ι)
    (f : ι → Point n → ℝ) (M : ℝ)
    (hm : ∀ a ∈ L, MemLp (f a) 2 volume)
    (hb : ∀ a ∈ L, lpNorm (f a) 2 volume ≤ M) :
    MemLp (fun x => (L.map (fun a => f a x)).sum) 2 volume ∧
      lpNorm (fun x => (L.map (fun a => f a x)).sum) 2 volume ≤ L.length * M := by
  induction L with
  | nil => simp only [List.map_nil, List.sum_nil, List.length_nil, Nat.cast_zero, zero_mul];
           exact ⟨by simp, by simp⟩
  | cons a L ih =>
    obtain ⟨hLm, hLb⟩ := ih (fun b h => hm b (by simp [h])) (fun b h => hb b (by simp [h]))
    have ham := hm a (by simp)
    have hab := hb a (by simp)
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    refine ⟨ham.add hLm, ?_⟩
    calc
      _ ≤ lpNorm (f a) 2 volume + lpNorm (fun x => (L.map (fun b => f b x)).sum) 2 volume :=
        lpNorm_add_le ham (by norm_num)
      _ ≤ M + L.length * M := add_le_add hab hLb
      _ = _ := by ring

/-- Full homogeneous product estimate for smooth representatives of the actual
bounded homogeneous graphs, with no global L2 assumption on either field.
The weak Leibniz extension to nonsmooth representatives is a separate step. -/
theorem smooth_homogeneous_product {n : ℕ} [NeZero n] {k : ℕ} (hk : 0 < k) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (U V : EAS.MixedSobolev.VelocitySpace n k ℝ)
      (BU BV : ℝ), 0 ≤ BU → 0 ≤ BV →
      (∀ a : Fin k → Fin n, ‖U.val.2 a‖ ≤ BU) →
      (∀ a : Fin k → Fin n, ‖V.val.2 a‖ ≤ BV) →
      ∀ (f g : Point n → ℝ), ContDiff ℝ (⊤ : ℕ∞) f → ContDiff ℝ (⊤ : ℕ∞) g →
      (U.val.1 : Point n → ℝ) =ᵐ[volume] f → (V.val.1 : Point n → ℝ) =ᵐ[volume] g →
      ∀ (α : List (Fin n)), α.length = k →
        MemLp (PDE.iteratedPartialDeriv α (fun x => f x * g x)) 2 volume ∧
        lpNorm (PDE.iteratedPartialDeriv α (fun x => f x * g x)) 2 volume ≤
          C * (‖U.val.1‖ * BV + ‖V.val.1‖ * BU) := by
  obtain ⟨K, hK, hterm⟩ := homogeneous_leibniz_term (n := n) hk
  refine ⟨2 ^ k * K, ?_, fun U V BU BV hBU hBV hU hV f g hf hg hUf hVg α hα => ?_⟩
  · have hp : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    nlinarith [mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hK)]
  have hfw (β : List (Fin n)) : HasWeakDerivativeOn Set.univ β U.val.1
      (PDE.iteratedPartialDeriv β f) := by
    apply (hasWeakDerivativeOn_iteratedPartialDeriv hf β).congr_ae
    · simpa only [domainMeasure, Measure.restrict_univ] using hUf.symm
    · exact Filter.EventuallyEq.rfl
  have hgw (β : List (Fin n)) : HasWeakDerivativeOn Set.univ β V.val.1
      (PDE.iteratedPartialDeriv β g) := by
    apply (hasWeakDerivativeOn_iteratedPartialDeriv hg β).congr_ae
    · simpa only [domainMeasure, Measure.restrict_univ] using hVg.symm
    · exact Filter.EventuallyEq.rfl
  let F (q : List (Fin n) × List (Fin n)) : Point n → ℝ :=
    fun x => PDE.iteratedPartialDeriv q.1 f x * PDE.iteratedPartialDeriv q.2 g x
  have hterms (q) (hq : q ∈ derivativeSplits α) :
      MemLp (F q) 2 volume ∧ lpNorm (F q) 2 volume ≤
        K * (‖U.val.1‖ * BV + ‖V.val.1‖ * BU) :=
    hterm U V BU BV hBU hBV hU hV q.1 q.2
      ((derivativeSplits_length hq).trans hα) _ _ (hfw q.1) (hgw q.2)
  obtain ⟨hm, hb⟩ := list_sum_L2_bound (derivativeSplits α) F
    (K * (‖U.val.1‖ * BV + ‖V.val.1‖ * BU))
    (fun q hq => (hterms q hq).1) (fun q hq => (hterms q hq).2)
  have he : PDE.iteratedPartialDeriv α (fun x => f x * g x) =
      fun x => ((derivativeSplits α).map (fun q => F q x)).sum :=
    funext (iteratedPartialDeriv_mul_eq_sum_split α f g hf hg)
  rw [he]
  refine ⟨hm, hb.trans_eq ?_⟩
  rw [length_derivativeSplits, hα, Nat.cast_pow, Nat.cast_ofNat]
  ring

end
end EAS.HomogeneousInterpolation

#print axioms EAS.HomogeneousInterpolation.list_sum_L2_bound
#print axioms EAS.HomogeneousInterpolation.smooth_homogeneous_product
