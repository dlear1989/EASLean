import EASD.HomogeneousDerivativeProducts

open MeasureTheory SobolevSpace SobolevSpace.GagliardoNirenberg
open scoped ENNReal

namespace EAS.HomogeneousInterpolation
noncomputable section

/-- Homogeneous GN including the bounded order-zero and L2 top-order endpoints.
This is the form needed to sum every term of a Leibniz expansion. -/
theorem homogeneous_GN_all_orders {n : ℕ} [NeZero n] {k : ℕ} (hk : 0 < k) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (U : EAS.MixedSobolev.VelocitySpace n k ℝ)
      (B : ℝ), 0 ≤ B → (∀ a : Fin k → Fin n, ‖U.val.2 a‖ ≤ B) →
      ∀ (α : List (Fin n)), α.length ≤ k →
      ∀ (d : EAS.MixedSobolev.Point n → ℝ), HasWeakDerivativeOn Set.univ α U.val.1 d →
        MemLp d (derivativeExponent k α.length) volume ∧
        lpNorm d (derivativeExponent k α.length) volume ≤
          C * ‖U.val.1‖ ^ (1 - (α.length : ℝ) / k) * B ^ ((α.length : ℝ) / k) := by
  obtain ⟨C, hC, hGN⟩ := homogeneous_GN_of_weak (n := n) k
  refine ⟨C, hC, fun U B hB htop α hαk d hd => ?_⟩
  by_cases hzero : α.length = 0
  · have hα : α = [] := List.length_eq_zero_iff.mp hzero
    subst α
    have hw : HasWeakDerivativeOn Set.univ [] U.val.1 U.val.1 :=
      SobolevSpace.hasWeakDerivativeOn_nil
        (((Lp.memLp U.val.1).locallyIntegrable le_top).locallyIntegrableOn Set.univ)
    have he : (U.val.1 : EAS.MixedSobolev.Point n → ℝ) =ᵐ[volume] d := by
      simpa only [domainMeasure, Measure.restrict_univ] using hw.unique_ae isOpen_univ hd
    simp only [List.length_nil, derivativeExponent_zero, Nat.cast_zero, zero_div,
      sub_zero, Real.rpow_one, Real.rpow_zero, mul_one]
    refine ⟨(Lp.memLp U.val.1).ae_eq he, ?_⟩
    have hn : lpNorm d ∞ volume = ‖U.val.1‖ := by
      change (eLpNorm d ∞ volume).toReal = _
      rw [← eLpNorm_congr_ae he]
      rfl
    rw [hn]
    exact le_mul_of_one_le_left (norm_nonneg _) hC
  by_cases htopEq : α.length = k
  · subst k
    have hw : HasWeakDerivativeOn Set.univ α U.val.1 (U.val.2 α.get) := by
      have hv := VectorValued.hasWeakDerivativeOn_real_iff.mp
        ((EAS.MixedSobolev.mem_graph_iff_weak U.val).mp U.property α.get)
      simpa only [List.ofFn_get, TopologicalSpace.Opens.coe_top] using hv
    have he : (U.val.2 α.get : EAS.MixedSobolev.Point n → ℝ) =ᵐ[volume] d := by
      simpa only [domainMeasure, Measure.restrict_univ] using hw.unique_ae isOpen_univ hd
    have hkR : (α.length : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
    simp only [derivativeExponent_self hk, div_self hkR, sub_self,
      Real.rpow_zero, Real.rpow_one, mul_one]
    refine ⟨(Lp.memLp (U.val.2 α.get)).ae_eq he, ?_⟩
    have hn : lpNorm d 2 volume = ‖U.val.2 α.get‖ := by
      change (eLpNorm d 2 volume).toReal = _
      rw [← eLpNorm_congr_ae he]
      rfl
    rw [hn]
    exact (htop α.get).trans (le_mul_of_one_le_left hB hC)
  exact hGN U B hB htop α (Nat.pos_of_ne_zero hzero) (lt_of_le_of_ne hαk htopEq) d hd

/-- Each ordered Leibniz term has the tame L2 bound, including the two endpoints. -/
theorem homogeneous_leibniz_term {n : ℕ} [NeZero n] {k : ℕ} (hk : 0 < k) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (U V : EAS.MixedSobolev.VelocitySpace n k ℝ)
      (BU BV : ℝ), 0 ≤ BU → 0 ≤ BV →
      (∀ a : Fin k → Fin n, ‖U.val.2 a‖ ≤ BU) →
      (∀ a : Fin k → Fin n, ‖V.val.2 a‖ ≤ BV) →
      ∀ (α β : List (Fin n)), α.length + β.length = k →
      ∀ (f g : EAS.MixedSobolev.Point n → ℝ),
      HasWeakDerivativeOn Set.univ α U.val.1 f → HasWeakDerivativeOn Set.univ β V.val.1 g →
        MemLp (fun x => f x * g x) 2 volume ∧
        lpNorm (fun x => f x * g x) 2 volume ≤ C * (‖U.val.1‖ * BV + ‖V.val.1‖ * BU) := by
  obtain ⟨K, hK, hGN⟩ := homogeneous_GN_all_orders (n := n) hk
  refine ⟨K ^ 2, by nlinarith, fun U V BU BV hBU hBV hU hV α β hsum f g hf hg => ?_⟩
  have hαk : α.length ≤ k := by omega
  have hβk : β.length ≤ k := by omega
  have hβeq : β.length = k - α.length := by omega
  have hfrac : (β.length : ℝ) / k = 1 - (α.length : ℝ) / k := by
    rw [hβeq, Nat.cast_sub hαk]
    have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
    field_simp
  obtain ⟨hfp, hfn⟩ := hGN U BU hBU hU α hαk f hf
  obtain ⟨hgp, hgn⟩ := hGN V BV hBV hV β hβk g hg
  apply tame_complementary_derivative_product hk hαk hfp
    (by simpa only [← hβeq] using hgp) (norm_nonneg _) hBU (norm_nonneg _) hBV (by linarith)
  · simpa only [mul_assoc] using hfn
  · rw [hfrac] at hgn
    have he : 1 - (1 - (α.length : ℝ) / k) = (α.length : ℝ) / k := by ring
    simpa only [he, hβeq, mul_assoc] using hgn


end
end EAS.HomogeneousInterpolation

#print axioms EAS.HomogeneousInterpolation.homogeneous_GN_all_orders

#print axioms EAS.HomogeneousInterpolation.homogeneous_leibniz_term
