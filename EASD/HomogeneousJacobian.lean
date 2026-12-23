import EASD.TransportJacobianBound
import EASD.VectorHomogeneousInclusion

open MeasureTheory SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal Sobolev

namespace EAS.HomogeneousInterpolation
noncomputable section

/-- The operator norm is controlled by the sum of the Euclidean column norms. -/
theorem operator_norm_le_columns {n : ℕ} (L : Point n →L[ℝ] Point n) :
    ‖L‖ ≤ ∑ i : Fin n, ‖L (EuclideanSpace.single i (1 : ℝ))‖ := by
  apply L.opNorm_le_bound (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  intro v
  have hv : (∑ i : Fin n, v i • EuclideanSpace.single i (1 : ℝ)) = v := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v
  have he : L v = ∑ i : Fin n, v i • L (EuclideanSpace.single i (1 : ℝ)) := by
    nth_rw 1 [← hv]
    rw [map_sum]
    simp only [map_smul]
  rw [he]
  calc
    _ ≤ ∑ i : Fin n, ‖v i • L (EuclideanSpace.single i (1 : ℝ))‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin n, ‖v‖ * ‖L (EuclideanSpace.single i (1 : ℝ))‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (PiLp.norm_apply_le v i) (norm_nonneg _)
    _ = _ := by rw [← Finset.mul_sum]; ring

/-- The existing homogeneous W1Infinity inclusion supplies an actual bounded
Jacobian for every smooth representative. No independent Jacobian hypothesis
is needed once the manuscript's Sobolev threshold holds. -/
theorem exists_homogeneous_jacobian {n K : ℕ} [NeZero n]
    (hK : (n : ℝ) < 2 * ((K : ℝ) - 1))
    (U : EAS.MixedSobolev.VelocitySpace n K (Point n))
    (u : Point n → Point n) (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hU : (U.val.1 : Point n → Point n) =ᵐ[volume] u) :
    ∃ J : Lp (Point n →L[ℝ] Point n) ∞ (volume : Measure (Point n)),
      (J : Point n → Point n →L[ℝ] Point n) =ᵐ[volume] fderiv ℝ u := by
  obtain ⟨V, hV⟩ := EAS.MixedSobolev.exists_vector_homogeneous_sobolev (r := 1) hK U
  have hcolmem (i : Fin n) : MemLp (PDE.partialDeriv i u) ∞ volume := by
    have hb : (V.val (baseIndex n 1) : Point n → Point n) =ᵐ[domainMeasure n Set.univ] u := by
      simpa only [domainMeasure, TopologicalSpace.Opens.coe_top, Measure.restrict_univ] using hV.trans hU
    have hw := (V.property.hasWeakDerivativeOn_list [i] (by simp)).congr_ae hb Filter.EventuallyEq.rfl
    have hc : VectorValued.HasWeakDerivativeOn ⊤ [i] u (PDE.partialDeriv i u) :=
      VectorValued.hasWeakDerivativeOn_iteratedPartialDeriv hu [i]
    have he := hw.ae_eq hc
    have hm := (Lp.memLp (V.val (derivIndexOfList [i] (by simp)))).ae_eq he
    simpa only [domainMeasure, TopologicalSpace.Opens.coe_top, Measure.restrict_univ] using hm
  let P (i : Fin n) : Lp (Point n) ∞ (volume : Measure (Point n)) :=
    (hcolmem i).toLp (PDE.partialDeriv i u)
  have hcols (i : Fin n) : ∀ᵐ x ∂volume, ‖PDE.partialDeriv i u x‖ ≤ ‖P i‖ := by
    filter_upwards [(hcolmem i).coeFn_toLp, EAS.MixedSobolev.base_ae_bound (P i)] with x hx hb
    change P i x = PDE.partialDeriv i u x at hx
    rw [← hx]
    exact hb
  have hJmem : MemLp (fderiv ℝ u) ∞ volume := by
    apply memLp_top_of_bound (hu.continuous_fderiv (by simp)).aestronglyMeasurable
      (∑ i : Fin n, ‖P i‖)
    filter_upwards [ae_all_iff.mpr hcols] with x hx
    apply (operator_norm_le_columns (fderiv ℝ u x)).trans
    apply Finset.sum_le_sum
    intro i hi
    exact hx i
  exact ⟨hJmem.toLp (fderiv ℝ u), hJmem.coeFn_toLp⟩

/-- The velocity commutator estimate under the manuscript's Sobolev threshold.
The Jacobian is obtained from the homogeneous inclusion, rather than imposed
as an independent PDE hypothesis. The velocity representative is still smooth. -/
theorem article_smooth_velocity_commutator {n m : ℕ} [NeZero n]
    (hm : (n : ℝ) / 2 + 1 < m) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (U : EAS.MixedSobolev.VelocitySpace n (m + 1) (Point n))
        (u : Point n → Point n), ContDiff ℝ (⊤ : ℕ∞) u →
      (U.val.1 : Point n → Point n) =ᵐ[volume] u →
      ∃ J : Lp (Point n →L[ℝ] Point n) ∞ (volume : Measure (Point n)),
        (J : Point n → Point n →L[ℝ] Point n) =ᵐ[volume] fderiv ℝ u ∧
        ∑ a : Fin (m + 1) → Fin n,
          lpNorm (fun x => PDE.iteratedPartialDeriv (List.ofFn a) (vectorAdvection u u) x -
            vectorAdvection u (PDE.iteratedPartialDeriv (List.ofFn a) u) x) 2 volume ≤
            C * ‖J‖ * EAS.MixedSobolev.topWordEnergy U := by
  have hmpos : 0 < m := by
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    exact_mod_cast (show (0 : ℝ) < m by linarith)
  obtain ⟨C, hC, hbound⟩ := self_transport_commutator_jacobian_bound (n := n) hmpos
  refine ⟨C, hC, fun U u hu hU => ?_⟩
  have hK : (n : ℝ) < 2 * (((m + 1 : ℕ) : ℝ) - 1) := by push_cast; linarith
  obtain ⟨J, hJ⟩ := exists_homogeneous_jacobian hK U u hu hU
  exact ⟨J, hJ, hbound U u hu hU J hJ⟩

end
end EAS.HomogeneousInterpolation

#print axioms EAS.HomogeneousInterpolation.operator_norm_le_columns
#print axioms EAS.HomogeneousInterpolation.exists_homogeneous_jacobian

#print axioms EAS.HomogeneousInterpolation.article_smooth_velocity_commutator
