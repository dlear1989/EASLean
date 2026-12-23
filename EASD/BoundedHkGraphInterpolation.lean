import EASD.BoundedHkInterpolation
import PDE.Spaces.Sobolev.GraphSpace.Representatives.Bridge

open MeasureTheory SobolevSpace SobolevSpace.GraphSpace SobolevSpace.GagliardoNirenberg
open scoped ENNReal Sobolev

namespace EAS.HomogeneousInterpolation

/-- The quantitative interpolation bound applies to the actual derivative
coordinates of a bounded Hk graph. No choice of intermediate derivatives or
extra norm assumptions on them remain. The original homogeneous velocity is
not automatically Hk, so that extension remains a separate step. -/
theorem bounded_Hk_graph_interpolation {n : ℕ} [NeZero n] (k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (U : W^{k,2}(ℝ^n)) (A B : ℝ),
      0 ≤ A → 0 ≤ B → (∀ᵐ x ∂volume, ‖baseRepresentative U x‖ ≤ A) →
      (∀ a : Fin k → Fin n,
        lpNorm (U.val (derivIndexOfList (List.ofFn a) (by simp)) : EuclideanSpace ℝ (Fin n) → ℝ)
          2 volume ≤ B) →
      ∀ (α : List (Fin n)) (_hα : 0 < α.length) (hαk : α.length < k),
        MemLp (U.val (derivIndexOfList α hαk.le) : EuclideanSpace ℝ (Fin n) → ℝ)
          (derivativeExponent k α.length) volume ∧
        lpNorm (U.val (derivIndexOfList α hαk.le) : EuclideanSpace ℝ (Fin n) → ℝ)
          (derivativeExponent k α.length) volume ≤
            C * A ^ (1 - (α.length : ℝ) / k) * B ^ ((α.length : ℝ) / k) := by
  obtain ⟨C, hC, hGN⟩ := bounded_Hk_interpolation (n := n) k
  refine ⟨C, hC, fun U A B hA hB hbase htop α hα hαk => ?_⟩
  let G (a : Fin k → Fin n) : EuclideanSpace ℝ (Fin n) → ℝ :=
    U.val (derivIndexOfList (List.ofFn a) (by simp))
  have hGmem (a : Fin k → Fin n) : MemLp (G a) 2 volume := by
    simpa only [domainMeasure, Measure.restrict_univ] using
      Lp.memLp (U.val (derivIndexOfList (List.ofFn a) (by simp)))
  have hGweak (a : Fin k → Fin n) : HasWeakDerivativeOn Set.univ (List.ofFn a)
      (toRepresentative U).toFun (G a) :=
    U.property.hasWeakDerivativeOn_list (List.ofFn a) (by simp)
  obtain ⟨g, _, hgw, hgp, hbound⟩ := hGN (toRepresentative U) A B hA hB hbase G hGmem hGweak htop α hα hαk
  have hw : HasWeakDerivativeOn Set.univ α (toRepresentative U).toFun
      (U.val (derivIndexOfList α hαk.le) : EuclideanSpace ℝ (Fin n) → ℝ) :=
    U.property.hasWeakDerivativeOn_list α hαk.le
  have hae : g =ᵐ[volume] (U.val (derivIndexOfList α hαk.le) : EuclideanSpace ℝ (Fin n) → ℝ) := by
    simpa only [domainMeasure, Measure.restrict_univ] using hgw.unique_ae isOpen_univ hw
  refine ⟨hgp.ae_eq hae, ?_⟩
  have hnorm : lpNorm g (derivativeExponent k α.length) volume =
      lpNorm (U.val (derivIndexOfList α hαk.le) : EuclideanSpace ℝ (Fin n) → ℝ)
        (derivativeExponent k α.length) volume := by
    change (eLpNorm g _ volume).toReal = (eLpNorm _ _ volume).toReal
    rw [eLpNorm_congr_ae hae]
  exact hnorm.symm.trans_le hbound

end EAS.HomogeneousInterpolation

#print axioms EAS.HomogeneousInterpolation.bounded_Hk_graph_interpolation
