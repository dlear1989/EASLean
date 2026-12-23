import EASD.TransportSplits
import EASD.GradientHomogeneousEstimates

open MeasureTheory SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal

namespace EAS.HomogeneousInterpolation
noncomputable section

/-- Smooth mixed derivatives can be based at any one gradient component. -/
theorem smooth_gradient_word_weak {n : ℕ} (f : Point n → ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (i : Fin n)
    (G : Lp ℝ ∞ (volume : Measure (Point n)))
    (hG : (G : Point n → ℝ) =ᵐ[volume] PDE.partialDeriv i f)
    (β : List (Fin n)) :
    HasWeakDerivativeOn Set.univ β G (PDE.iteratedPartialDeriv (i :: β) f) := by
  have hfi : ContDiff ℝ (⊤ : ℕ∞) (PDE.partialDeriv i f) :=
    PDE.contDiff_top_iteratedPartialDeriv hf [i]
  have he : PDE.iteratedPartialDeriv β (PDE.partialDeriv i f) =
      PDE.iteratedPartialDeriv (i :: β) f := by
    funext x
    rw [← PDE.iteratedPartialDeriv_append_single β i f x]
    have hp : (β ++ [i]).Perm ([i] ++ β) := List.perm_append_comm
    simpa only [List.singleton_append] using
      congrFun (iteratedPartialDeriv_congr_perm_smooth hf hp) x
  apply (hasWeakDerivativeOn_iteratedPartialDeriv hfi β).congr_ae
  · simpa only [domainMeasure, Measure.restrict_univ] using hG.symm
  · exact Filter.EventuallyEq.of_eq he

/-- High-order scalar directional transport commutator estimate for smooth
representatives. The lower endpoint is the gradient LInfinity norm, as in the
manuscript, rather than a coarse full velocity graph norm. -/
theorem smooth_transport_commutator_bound {n : ℕ} [NeZero n] {k : ℕ} (hk : 0 < k) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (U V : EAS.MixedSobolev.VelocitySpace n (k + 1) ℝ)
      (AF AG BU BV : ℝ), 0 ≤ AF → 0 ≤ AG → 0 ≤ BU → 0 ≤ BV →
      (∀ a : Fin (k + 1) → Fin n, ‖U.val.2 a‖ ≤ BU) →
      (∀ a : Fin (k + 1) → Fin n, ‖V.val.2 a‖ ≤ BV) →
      ∀ (f g : Point n → ℝ), ContDiff ℝ (⊤ : ℕ∞) f → ContDiff ℝ (⊤ : ℕ∞) g →
      (U.val.1 : Point n → ℝ) =ᵐ[volume] f → (V.val.1 : Point n → ℝ) =ᵐ[volume] g →
      ∀ GF GG : Fin n → Lp ℝ ∞ (volume : Measure (Point n)),
      (∀ i, (GF i : Point n → ℝ) =ᵐ[volume] PDE.partialDeriv i f) →
      (∀ i, (GG i : Point n → ℝ) =ᵐ[volume] PDE.partialDeriv i g) →
      (∀ i, ‖GF i‖ ≤ AF) → (∀ i, ‖GG i‖ ≤ AG) →
      ∀ (α : List (Fin n)), α.length = k + 1 → ∀ i : Fin n,
      MemLp (fun x => PDE.iteratedPartialDeriv α (fun y => f y * PDE.partialDeriv i g y) x -
        f x * PDE.partialDeriv i (PDE.iteratedPartialDeriv α g) x) 2 volume ∧
      lpNorm (fun x => PDE.iteratedPartialDeriv α (fun y => f y * PDE.partialDeriv i g y) x -
        f x * PDE.partialDeriv i (PDE.iteratedPartialDeriv α g) x) 2 volume ≤
          C * (AF * BV + AG * BU) := by
  obtain ⟨K, hK, hprod⟩ := gradient_homogeneous_product (n := n) hk
  refine ⟨2 ^ (k + 1) * K, ?_, fun U V AF AG BU BV hAF hAG hBU hBV hU hV
    f g hf hg hUf hVg GF GG hGF hGG hGFn hGGn α hα i => ?_⟩
  · have hp : (1 : ℝ) ≤ 2 ^ (k + 1) := one_le_pow₀ (by norm_num)
    nlinarith [mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hK)]
  have hfirstF (b : Fin n) : HasWeakDerivativeOn Set.univ [b] U.val.1 (GF b) := by
    apply (hasWeakDerivativeOn_iteratedPartialDeriv hf [b]).congr_ae
    · simpa only [domainMeasure, Measure.restrict_univ] using hUf.symm
    · simpa only [domainMeasure, Measure.restrict_univ, PDE.iteratedPartialDeriv] using (hGF b).symm
  have hfirstG : HasWeakDerivativeOn Set.univ [i] V.val.1 (GG i) := by
    apply (hasWeakDerivativeOn_iteratedPartialDeriv hg [i]).congr_ae
    · simpa only [domainMeasure, Measure.restrict_univ] using hVg.symm
    · simpa only [domainMeasure, Measure.restrict_univ, PDE.iteratedPartialDeriv] using (hGG i).symm
  let F (q : List (Fin n) × List (Fin n)) : Point n → ℝ :=
    fun x => PDE.iteratedPartialDeriv q.1 f x * PDE.iteratedPartialDeriv q.2 (PDE.partialDeriv i g) x
  have hterms (q) (hq : q ∈ transportSplits α) :
      MemLp (F q) 2 volume ∧ lpNorm (F q) 2 volume ≤ K * (AF * BV + AG * BU) := by
    rcases q with ⟨β, γ⟩
    have hβ := transportSplits_first_positive hq
    have hlen := transportSplits_length hq
    cases β with
    | nil => simp at hβ
    | cons b β =>
      have hsum : β.length + γ.length = k := by simp only [List.length_cons] at hlen; omega
      have hwg : HasWeakDerivativeOn Set.univ γ (GG i)
          (PDE.iteratedPartialDeriv γ (PDE.partialDeriv i g)) := by
        apply (hasWeakDerivativeOn_iteratedPartialDeriv
          (PDE.contDiff_top_iteratedPartialDeriv hg [i]) γ).congr_ae
        · simpa only [domainMeasure, Measure.restrict_univ, PDE.iteratedPartialDeriv] using (hGG i).symm
        · exact Filter.EventuallyEq.rfl
      obtain ⟨hm, hb⟩ := hprod U V b i (GF b) (GG i) (hfirstF b) hfirstG
        BU BV hBU hBV hU hV β γ hsum _ _
        (smooth_gradient_word_weak f hf b (GF b) (hGF b) β) hwg
      refine ⟨hm, hb.trans ?_⟩
      gcongr
      · exact hGFn b
      · exact hGGn i
  obtain ⟨hm, hb⟩ := list_sum_L2_bound (transportSplits α) F (K * (AF * BV + AG * BU))
    (fun q hq => (hterms q hq).1) (fun q hq => (hterms q hq).2)
  have he : (fun x => PDE.iteratedPartialDeriv α (fun y => f y * PDE.partialDeriv i g y) x -
      f x * PDE.partialDeriv i (PDE.iteratedPartialDeriv α g) x) =
        fun x => ((transportSplits α).map (fun q => F q x)).sum :=
    funext (smooth_transport_commutator_expansion α i f g hf hg)
  rw [he]
  refine ⟨hm, hb.trans ?_⟩
  have hM : 0 ≤ K * (AF * BV + AG * BU) :=
    mul_nonneg (by linarith) (add_nonneg (mul_nonneg hAF hBV) (mul_nonneg hAG hBU))
  calc
    _ ≤ (2 ^ α.length : ℕ) * (K * (AF * BV + AG * BU)) := by
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast transportSplits_card_le α) hM
    _ = _ := by rw [hα, Nat.cast_pow, Nat.cast_ofNat]; ring

end
end EAS.HomogeneousInterpolation

#print axioms EAS.HomogeneousInterpolation.smooth_gradient_word_weak
#print axioms EAS.HomogeneousInterpolation.smooth_transport_commutator_bound
