import EASD.HomogeneousProductGraph

open MeasureTheory SobolevSpace SobolevSpace.GagliardoNirenberg
open scoped ENNReal

namespace EAS.HomogeneousInterpolation
noncomputable section

/-- The canonical continuous Leibniz term has the sharp tame endpoint bound. -/
theorem homogeneousLeibnizTermCLM_bound {n k : ℕ} [NeZero n] (hk : 0 < k) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (U V : EAS.MixedSobolev.VelocitySpace n k ℝ)
      (BU BV : ℝ), 0 ≤ BU → 0 ≤ BV →
      (∀ a : Fin k → Fin n, ‖U.val.2 a‖ ≤ BU) →
      (∀ a : Fin k → Fin n, ‖V.val.2 a‖ ≤ BV) →
      ∀ (β γ : List (Fin n)), β.length + γ.length = k →
      ‖homogeneousLeibnizTermCLM hk β γ U V‖ ≤
        C * (‖U.val.1‖ * BV + ‖V.val.1‖ * BU) := by
  obtain ⟨C, hC, hterm⟩ := homogeneous_leibniz_term (n := n) hk
  refine ⟨C, hC, fun U V BU BV hBU hBV hU hV β γ hs => ?_⟩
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
  have hn := (hterm U V BU BV hBU hBV hU hV β γ hs
    (derivativeWordCLM hk β hb U) (derivativeWordCLM hk γ hc V)
    (derivativeWordCLM_weak hk β hb U) (derivativeWordCLM_weak hk γ hc V)).2
  unfold homogeneousLeibnizTermCLM
  rw [dite_eq_left hs]
  change (eLpNorm ((ContinuousLinearMap.mul ℝ ℝ).holder 2
    (derivativeWordCLM hk β hb U) (derivativeWordCLM hk γ hc V)) 2 volume).toReal ≤ _
  have he := (ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := 2)
    (derivativeWordCLM hk β hb U) (derivativeWordCLM hk γ hc V)
  change ((ContinuousLinearMap.mul ℝ ℝ).holder 2
      (derivativeWordCLM hk β hb U) (derivativeWordCLM hk γ hc V) : Point n → ℝ)
      =ᵐ[volume] (fun x => derivativeWordCLM hk β hb U x * derivativeWordCLM hk γ hc V x) at he
  rw [eLpNorm_congr_ae he]
  exact hn

/-- Norm bound for a list sum, retaining the multiplicities of derivative words. -/
theorem norm_list_sum_bound {ι F : Type*} [NormedAddCommGroup F] (L : List ι)
    (f : ι → F) (M : ℝ) (hf : ∀ i ∈ L, ‖f i‖ ≤ M) :
    ‖(L.map f).sum‖ ≤ L.length * M := by
  induction L with
  | nil => simp
  | cons i L ih =>
    have hi := hf i (by simp)
    have hs := ih (fun j hj => hf j (by simp [hj]))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    exact (norm_add_le _ _).trans ((add_le_add hi hs).trans_eq (by ring))

/-- Full tame top-derivative estimate for the actual weak product jet. No
smoothness or L2 norm of either zero-order field is assumed. -/
theorem homogeneousProductAmbient_top_tame {n k : ℕ} [NeZero n] (hk : 0 < k) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (U V : EAS.MixedSobolev.VelocitySpace n k ℝ)
      (BU BV : ℝ), 0 ≤ BU → 0 ≤ BV →
      (∀ a : Fin k → Fin n, ‖U.val.2 a‖ ≤ BU) →
      (∀ a : Fin k → Fin n, ‖V.val.2 a‖ ≤ BV) →
      ∀ a : Fin k → Fin n,
      ‖(homogeneousProductAmbient hk U V).2 a‖ ≤
        C * (‖U.val.1‖ * BV + ‖V.val.1‖ * BU) := by
  obtain ⟨C, hC, hterm⟩ := homogeneousLeibnizTermCLM_bound (n := n) hk
  refine ⟨2 ^ k * C, ?_, fun U V BU BV hBU hBV hU hV a => ?_⟩
  · have hp : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    nlinarith [mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hC)]
  have ht := norm_list_sum_bound (derivativeSplits (List.ofFn a))
    (fun q => homogeneousLeibnizTermCLM hk q.1 q.2 U V)
    (C * (‖U.val.1‖ * BV + ‖V.val.1‖ * BU)) (fun q hq =>
      hterm U V BU BV hBU hBV hU hV q.1 q.2
        (by simpa only [List.length_ofFn] using derivativeSplits_length hq))
  apply ht.trans_eq
  rw [length_derivativeSplits, List.length_ofFn, Nat.cast_pow, Nat.cast_ofNat]
  ring

/-- The tame estimate in the explicit quadratic top-word energy convention. -/
theorem homogeneousProduct_top_energy_tame {n k : ℕ} [NeZero n] (hk : 0 < k) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (U V : EAS.MixedSobolev.VelocitySpace n k ℝ),
      ∀ a : Fin k → Fin n,
      ‖(homogeneousProductAmbient hk U V).2 a‖ ≤
        C * (‖U.val.1‖ * EAS.MixedSobolev.topWordEnergy V +
          ‖V.val.1‖ * EAS.MixedSobolev.topWordEnergy U) := by
  obtain ⟨C, hC, hbound⟩ := homogeneousProductAmbient_top_tame (n := n) hk
  exact ⟨C, hC, fun U V => hbound U V (EAS.MixedSobolev.topWordEnergy U)
    (EAS.MixedSobolev.topWordEnergy V) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    (topWordEnergy_coordinate_bound U) (topWordEnergy_coordinate_bound V)⟩

end
end EAS.HomogeneousInterpolation

#print axioms EAS.HomogeneousInterpolation.homogeneousLeibnizTermCLM_bound
#print axioms EAS.HomogeneousInterpolation.norm_list_sum_bound
#print axioms EAS.HomogeneousInterpolation.homogeneousProductAmbient_top_tame
#print axioms EAS.HomogeneousInterpolation.homogeneousProduct_top_energy_tame
