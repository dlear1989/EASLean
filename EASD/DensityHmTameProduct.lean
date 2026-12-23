import EASD.DensityHomogeneousBridge
import PDE.Spaces.Sobolev.Fractional.Integer.NormComparison

open MeasureTheory SobolevSpace SobolevSpace.GraphSpace SobolevSpace.Fractional
open scoped ENNReal Sobolev

namespace EAS.HomogeneousInterpolation
noncomputable section

/-- The density Hm product has the manuscript's asymmetric tame bound:
||r*u||Hm <= C(||u||Infinity ||r||Hm + ||r||Infinity B_u).
The coefficient is bounded homogeneous, not assumed globally L2. -/
theorem exists_density_Hm_tame_product {n m : ℕ} [NeZero n] (hm0 : 0 < m)
    (hm : (n : ℝ) < 2 * m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (R : W^{m,2}(ℝ^n))
      (r : Lp ℝ ∞ (volume : Measure (Point n))),
      baseRepresentative R =ᵐ[volume] r →
      ∀ (U : EAS.MixedSobolev.VelocitySpace n m ℝ) (B : ℝ), 0 ≤ B →
      (∀ a : Fin m → Fin n, ‖U.val.2 a‖ ≤ B) →
      ∃ Q : W^{m,2}(ℝ^n),
        baseRepresentative Q =ᵐ[volume] (fun x => baseRepresentative R x * U.val.1 x) ∧
        ‖Q‖ ≤ C * (‖U.val.1‖ * ‖R‖ + ‖r‖ * B) := by
  obtain ⟨K, hK, htame⟩ := homogeneousProductAmbient_top_tame (n := n) hm0
  let N : ℝ := toWkpSpaceNormBound n m * besselWeightBound n m
  have hN : 0 ≤ N := mul_nonneg toWkpSpaceNormBound_nonneg (besselWeightBound_nonneg n m)
  refine ⟨N * (1 + n * K), mul_nonneg hN (by positivity), fun R r hr U B hB htop => ?_⟩
  obtain ⟨Q, hQ⟩ := EAS.MixedSobolev.exists_scalar_Hm_product hm le_rfl R U
  let S := densityHomogeneousGraph R r hr
  let μ : SobolevSpace.Approximation.Mollifier n := SobolevSpace.Approximation.standardMollifier n
  let P := homogeneousProduct hm0 hm μ S U
  have hP : (P.val.1 : Point n → ℝ) =ᵐ[volume] fun x => r x * U.val.1 x :=
    homogeneousProductAmbient_base_ae hm0 S U
  have hb : baseRepresentative Q =ᵐ[volume] P.val.1 := by
    filter_upwards [hQ, hP, hr] with x hqx hpx hrx
    rw [hqx, hpx, hrx]
  have hrow (a : Fin m → Fin n) :
      ‖Q.val (derivIndexOfList (List.ofFn a) (by simp))‖ ≤ K * (‖r‖ * B + ‖U.val.1‖ * ‖R‖) := by
    have hwP := VectorValued.hasWeakDerivativeOn_real_iff.mp
      ((EAS.MixedSobolev.mem_graph_iff_weak P.val).mp P.property a)
    have hb' : (P.val.1 : Point n → ℝ) =ᵐ[domainMeasure n Set.univ] baseRepresentative Q := by
      simpa only [domainMeasure, Measure.restrict_univ] using hb.symm
    have he : (Q.val (derivIndexOfList (List.ofFn a) (by simp)) : Point n → ℝ) =ᵐ[volume] P.val.2 a := by
      simpa only [domainMeasure, Measure.restrict_univ, TopologicalSpace.Opens.coe_top] using
        (Q.property.hasWeakDerivativeOn_list (List.ofFn a) (by simp)).unique_ae isOpen_univ
          (hwP.congr_ae hb' Filter.EventuallyEq.rfl)
    have hcls : wholeSpaceL2Equiv (Q.val (derivIndexOfList (List.ofFn a) (by simp))) = P.val.2 a :=
      Lp.ext ((wholeSpaceL2Equiv_ae _).trans he)
    calc
      _ = ‖wholeSpaceL2Equiv (Q.val (derivIndexOfList (List.ofFn a) (by simp)))‖ :=
        (wholeSpaceL2Equiv.norm_map _).symm
      _ = ‖P.val.2 a‖ := congrArg norm hcls
      _ ≤ _ := htame S U ‖R‖ B (norm_nonneg R) hB
        (densityHomogeneousGraph_top_bound R r hr) htop a
  let bR : Lp ℝ 2 (volume : Measure (Point n)) := wholeSpaceL2Equiv (R.val (baseIndex n m))
  let bQ : Lp ℝ 2 (volume : Measure (Point n)) := wholeSpaceL2Equiv (Q.val (baseIndex n m))
  have hbasecls : bQ = U.val.1 • bR := by
    apply Lp.ext
    filter_upwards [wholeSpaceL2Equiv_ae (Q.val (baseIndex n m)),
      wholeSpaceL2Equiv_ae (R.val (baseIndex n m)), hQ,
      Lp.coeFn_lpSMul (r := 2) U.val.1 bR] with x hqx hrx hprod hmul
    rw [hmul]
    change bQ x = U.val.1 x * bR x
    change bQ x = baseRepresentative Q x at hqx
    change bR x = baseRepresentative R x at hrx
    rw [hqx, hrx, hprod]
    ring
  have hbase : ‖Q.val (baseIndex n m)‖ ≤ ‖U.val.1‖ * ‖R‖ := by
    calc
      _ = ‖bQ‖ := (wholeSpaceL2Equiv.norm_map _).symm
      _ = ‖(U.val.1 • bR : Lp ℝ 2 (volume : Measure (Point n)))‖ := congrArg norm hbasecls
      _ ≤ ‖U.val.1‖ * ‖bR‖ := Lp.norm_smul_le _ _
      _ ≤ ‖U.val.1‖ * ‖R‖ := mul_le_mul_of_nonneg_left
        ((wholeSpaceL2Equiv.norm_map _).le.trans (PiLp.norm_apply_le R.val _)) (norm_nonneg _)
  have hpure (j : Fin n) : ‖Q.val (topPureDerivIndex n m j)‖ ≤ K * (‖r‖ * B + ‖U.val.1‖ * ‖R‖) := by
    have hi : derivIndexOfList (List.replicate m j) (by simp) = topPureDerivIndex n m j := by
      simpa only [topPureDerivIndex_toList] using derivIndexOfList_toList (topPureDerivIndex n m j)
        (topPureDerivIndex n m j).toList_length_le
    have he := hrow (fun _ => j)
    simpa only [List.ofFn_const, topPureDerivIndex_toList, hi] using he
  have hsum : (∑ j : Fin n, ‖Q.val (topPureDerivIndex n m j)‖) ≤
      n * (K * (‖r‖ * B + ‖U.val.1‖ * ‖R‖)) := by
    calc
      _ ≤ ∑ _j : Fin n, K * (‖r‖ * B + ‖U.val.1‖ * ‖R‖) := Finset.sum_le_sum (fun j _ => hpure j)
      _ = _ := by simp
  refine ⟨Q, hQ, ?_⟩
  calc
    ‖Q‖ ≤ N * (‖Q.val (baseIndex n m)‖ + ∑ j : Fin n, ‖Q.val (topPureDerivIndex n m j)‖) :=
      norm_le_base_add_sum_top Q hm0
    _ ≤ N * (‖U.val.1‖ * ‖R‖ + n * (K * (‖r‖ * B + ‖U.val.1‖ * ‖R‖))) :=
      mul_le_mul_of_nonneg_left (add_le_add hbase hsum) hN
    _ ≤ N * ((1 + n * K) * (‖U.val.1‖ * ‖R‖ + ‖r‖ * B)) := by
      apply mul_le_mul_of_nonneg_left _ hN
      nlinarith [mul_nonneg (norm_nonneg r) hB]
    _ = _ := by ring

end
end EAS.HomogeneousInterpolation

#print axioms EAS.HomogeneousInterpolation.exists_density_Hm_tame_product
