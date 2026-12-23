import EASD.GlobalHomogeneousInterpolation
import EASD.TameInterpolation
import EASD.VelocityTopEnergy

open MeasureTheory SobolevSpace SobolevSpace.GagliardoNirenberg
open scoped ENNReal

namespace EAS.HomogeneousInterpolation
noncomputable section

/-- The global GN estimate holds for every existing weak derivative, not only
for the representative chosen by the existence theorem. -/
theorem homogeneous_GN_of_weak {n : ℕ} [NeZero n] (k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (U : EAS.MixedSobolev.VelocitySpace n k ℝ)
      (B : ℝ), 0 ≤ B → (∀ a : Fin k → Fin n, ‖U.val.2 a‖ ≤ B) →
      ∀ (α : List (Fin n)), 0 < α.length → α.length < k →
      ∀ (d : EAS.MixedSobolev.Point n → ℝ), HasWeakDerivativeOn Set.univ α U.val.1 d →
        MemLp d (derivativeExponent k α.length) volume ∧
        lpNorm d (derivativeExponent k α.length) volume ≤
          C * ‖U.val.1‖ ^ (1 - (α.length : ℝ) / k) * B ^ ((α.length : ℝ) / k) := by
  obtain ⟨C, hC, hGN⟩ := global_homogeneous_GN (n := n) k
  refine ⟨C, hC, fun U B hB htop α hα hαk d hd => ?_⟩
  obtain ⟨g, hgw, hgp, hbound⟩ := hGN U B hB htop α hα hαk
  have he : g =ᵐ[volume] d := by
    simpa only [domainMeasure, Measure.restrict_univ] using hgw.unique_ae isOpen_univ hd
  refine ⟨hgp.ae_eq he, ?_⟩
  have heq : lpNorm g (derivativeExponent k α.length) volume = lpNorm d (derivativeExponent k α.length) volume := by
    change (eLpNorm _ _ volume).toReal = (eLpNorm _ _ volume).toReal
    rw [eLpNorm_congr_ae he]
  exact heq.symm.trans_le hbound

/-- Complementary positive-order derivatives of two actual homogeneous data
multiply in L2 with the tame endpoint bound. The GN assumptions of the earlier
analytic reduction are now discharged for the original bounded fields. -/
theorem homogeneous_complementary_product {n : ℕ} [NeZero n] (k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (U V : EAS.MixedSobolev.VelocitySpace n k ℝ)
      (BU BV : ℝ), 0 ≤ BU → 0 ≤ BV →
      (∀ a : Fin k → Fin n, ‖U.val.2 a‖ ≤ BU) →
      (∀ a : Fin k → Fin n, ‖V.val.2 a‖ ≤ BV) →
      ∀ (α β : List (Fin n)), 0 < α.length → 0 < β.length → α.length + β.length = k →
      ∀ (f g : EAS.MixedSobolev.Point n → ℝ),
      HasWeakDerivativeOn Set.univ α U.val.1 f → HasWeakDerivativeOn Set.univ β V.val.1 g →
        MemLp (fun x => f x * g x) 2 volume ∧
        lpNorm (fun x => f x * g x) 2 volume ≤ C * (‖U.val.1‖ * BV + ‖V.val.1‖ * BU) := by
  obtain ⟨K, hK, hGN⟩ := homogeneous_GN_of_weak (n := n) k
  refine ⟨K ^ 2, by nlinarith, fun U V BU BV hBU hBV hU hV α β hα hβ hsum f g hf hg => ?_⟩
  have hk : 0 < k := by omega
  have hαk : α.length < k := by omega
  have hβk : β.length < k := by omega
  have hβeq : β.length = k - α.length := by omega
  have hfrac : (β.length : ℝ) / k = 1 - (α.length : ℝ) / k := by
    rw [hβeq, Nat.cast_sub hαk.le]
    have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
    field_simp
  obtain ⟨hfp, hfn⟩ := hGN U BU hBU hU α hα hαk f hf
  obtain ⟨hgp, hgn⟩ := hGN V BV hBV hV β hβ hβk g hg
  apply tame_complementary_derivative_product hk hαk.le hfp
    (by simpa only [← hβeq] using hgp) (norm_nonneg _) hBU (norm_nonneg _) hBV (by linarith)
  · simpa only [mul_assoc] using hfn
  · rw [hfrac] at hgn
    have he : 1 - (1 - (α.length : ℝ) / k) = (α.length : ℝ) / k := by ring
    simpa only [he, hβeq, mul_assoc] using hgn

/-- The manuscript's quadratic top-derivative energy controls each ordered word. -/
theorem topWordEnergy_coordinate_bound {n k : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (U : EAS.MixedSobolev.VelocitySpace n k F) (a : Fin k → Fin n) :
    ‖U.val.2 a‖ ≤ EAS.MixedSobolev.topWordEnergy U := by
  apply Real.le_sqrt_of_sq_le
  exact Finset.single_le_sum (s := Finset.univ)
    (fun b _ => sq_nonneg ‖U.val.2 b‖) (Finset.mem_univ a)

end
end EAS.HomogeneousInterpolation

#print axioms EAS.HomogeneousInterpolation.homogeneous_GN_of_weak
#print axioms EAS.HomogeneousInterpolation.homogeneous_complementary_product
#print axioms EAS.HomogeneousInterpolation.topWordEnergy_coordinate_bound
