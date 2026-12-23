import EASD.HomogeneousMap
import PDE.Analysis.MeasureTheory.Lp.FiniteCoordinates

open MeasureTheory SobolevSpace SobolevSpace.GagliardoNirenberg
open scoped ENNReal

namespace EAS.HomogeneousInterpolation
noncomputable section

set_option maxHeartbeats 800000 in
/-- Euclidean coordinate projections are contractions. -/
theorem euclidean_projection_norm_le_one {n : ℕ} (i : Fin n) :
    ‖(EuclideanSpace.proj i : EAS.MixedSobolev.Point n →L[ℝ] ℝ)‖ ≤ 1 := by
  apply (EuclideanSpace.proj i : EAS.MixedSobolev.Point n →L[ℝ] ℝ).opNorm_le_bound (by norm_num)
  intro x
  change ‖x i‖ ≤ 1 * ‖x‖
  simpa only [one_mul] using PiLp.norm_apply_le x i

set_option maxHeartbeats 800000 in
/-- Homogeneous GN for every genuine vector-valued weak derivative. The finite
coordinate assembly uses PDEAtlas; the original vector field is not assumed L2. -/
theorem vector_homogeneous_GN_of_weak {n : ℕ} [NeZero n] (k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (U : EAS.MixedSobolev.VelocitySpace n k (EAS.MixedSobolev.Point n))
      (B : ℝ), 0 ≤ B → (∀ a : Fin k → Fin n, ‖U.val.2 a‖ ≤ B) →
      ∀ (α : List (Fin n)), 0 < α.length → α.length < k →
      ∀ (d : EAS.MixedSobolev.Point n → EAS.MixedSobolev.Point n),
      VectorValued.HasWeakDerivativeOn ⊤ α U.val.1 d →
        MemLp d (derivativeExponent k α.length) volume ∧
        lpNorm d (derivativeExponent k α.length) volume ≤
          C * ‖U.val.1‖ ^ (1 - (α.length : ℝ) / k) * B ^ ((α.length : ℝ) / k) := by
  obtain ⟨K, hK, hGN⟩ := homogeneous_GN_of_weak (n := n) k
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  refine ⟨n * K, by nlinarith [mul_nonneg (sub_nonneg.mpr hn) (sub_nonneg.mpr hK)], fun U B hB htop α hα hαk d hd => ?_⟩
  have hk : 0 < (k : ℝ) := by exact_mod_cast hα.trans hαk
  have hθ : 0 ≤ 1 - (α.length : ℝ) / k := by
    have hi : (α.length : ℝ) / k < 1 :=
      (div_lt_one hk).mpr (by exact_mod_cast hαk)
    linarith
  have hcoord (i : Fin n) :
      MemLp (fun x => d x i) (derivativeExponent k α.length) volume ∧
        lpNorm (fun x => d x i) (derivativeExponent k α.length) volume ≤
          K * ‖U.val.1‖ ^ (1 - (α.length : ℝ) / k) * B ^ ((α.length : ℝ) / k) := by
    let L : EAS.MixedSobolev.Point n →L[ℝ] ℝ := EuclideanSpace.proj i
    let S := EAS.MixedSobolev.mapHomogeneous L U
    have hLn : ‖L‖ ≤ 1 := euclidean_projection_norm_le_one i
    have hbase : ‖S.val.1‖ ≤ ‖U.val.1‖ :=
      (EAS.MixedSobolev.mapHomogeneous_base_norm L U).trans
        (mul_le_of_le_one_left (norm_nonneg _) hLn)
    have htopS (a : Fin k → Fin n) : ‖S.val.2 a‖ ≤ B :=
      ((EAS.MixedSobolev.mapHomogeneous_top_norm L U a).trans
        (mul_le_of_le_one_left (norm_nonneg _) hLn)).trans (htop a)
    have hw : HasWeakDerivativeOn Set.univ α S.val.1 (fun x => d x i) :=
      VectorValued.hasWeakDerivativeOn_real_iff.mp
        (EAS.MixedSobolev.mapHomogeneous_weak L U α d hd)
    obtain ⟨hm, hb⟩ := hGN S B hB htopS α hα hαk (fun x => d x i) hw
    refine ⟨hm, hb.trans ?_⟩
    gcongr
  let : Fact (1 ≤ derivativeExponent k α.length) :=
    ⟨(by norm_num : (1 : ℝ≥0∞) ≤ 2).trans (two_le_derivativeExponent hαk.le)⟩
  refine ⟨memLp_piLp_iff.mpr (fun i => (hcoord i).1), ?_⟩
  calc
    _ ≤ ∑ i : Fin n, lpNorm (fun x => d x i) (derivativeExponent k α.length) volume :=
      lpNorm_piLp_le_sum d (fun i => (hcoord i).1)
    _ ≤ ∑ _i : Fin n, K * ‖U.val.1‖ ^ (1 - (α.length : ℝ) / k) * B ^ ((α.length : ℝ) / k) :=
      Finset.sum_le_sum (fun i _ => (hcoord i).2)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

end
end EAS.HomogeneousInterpolation

#print axioms EAS.HomogeneousInterpolation.euclidean_projection_norm_le_one
#print axioms EAS.HomogeneousInterpolation.vector_homogeneous_GN_of_weak
