import EASD.VectorTransportBound

open MeasureTheory
open scoped ENNReal

namespace EAS.HomogeneousInterpolation
noncomputable section

/-- The actual LInfinity Jacobian supplies all scalar gradient components
contractively. Consequently the full smooth nonlinear commutator is bounded by
||Du||Infinity times the homogeneous top energy, as in the manuscript. -/
theorem self_transport_commutator_jacobian_bound {n : ℕ} [NeZero n] {k : ℕ} (hk : 0 < k) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (U : EAS.MixedSobolev.VelocitySpace n (k + 1) (Point n))
        (u : Point n → Point n), ContDiff ℝ (⊤ : ℕ∞) u →
      (U.val.1 : Point n → Point n) =ᵐ[volume] u →
      ∀ J : Lp (Point n →L[ℝ] Point n) ∞ (volume : Measure (Point n)),
      (J : Point n → Point n →L[ℝ] Point n) =ᵐ[volume] fderiv ℝ u →
      ∑ a : Fin (k + 1) → Fin n,
        lpNorm (fun x => PDE.iteratedPartialDeriv (List.ofFn a) (vectorAdvection u u) x -
          vectorAdvection u (PDE.iteratedPartialDeriv (List.ofFn a) u) x) 2 volume ≤
          C * ‖J‖ * EAS.MixedSobolev.topWordEnergy U := by
  obtain ⟨C, hC, hbound⟩ := vector_self_transport_commutator_sum (n := n) hk
  refine ⟨C, hC, fun U u hu hU J hJ => ?_⟩
  let L (l i : Fin n) : (Point n →L[ℝ] Point n) →L[ℝ] ℝ :=
    (EuclideanSpace.proj l : Point n →L[ℝ] ℝ).comp
      (ContinuousLinearMap.apply ℝ (Point n) (EuclideanSpace.single i (1 : ℝ)))
  let G (l i : Fin n) : Lp ℝ ∞ (volume : Measure (Point n)) := (L l i).compLp J
  have hG (l i : Fin n) : (G l i : Point n → ℝ) =ᵐ[volume]
      PDE.partialDeriv i (fun x => u x l) := by
    filter_upwards [(L l i).coeFn_compLp J, hJ] with x hx hy
    change (L l i).compLp J x = _
    rw [hx, hy]
    change PDE.partialDeriv i u x l = _
    exact partial_coordinate u hu i l x
  have hGn (l i : Fin n) : ‖G l i‖ ≤ ‖J‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [(L l i).coeFn_compLp J] with x hx
    rw [hx]
    change ‖(J x (EuclideanSpace.single i (1 : ℝ))) l‖ ≤ ‖J x‖
    calc
      _ ≤ ‖J x (EuclideanSpace.single i (1 : ℝ))‖ := PiLp.norm_apply_le _ l
      _ ≤ ‖J x‖ * ‖EuclideanSpace.single i (1 : ℝ)‖ := (J x).le_opNorm _
      _ = _ := by simp only [PiLp.norm_single, norm_one, mul_one]
  exact hbound U ‖J‖ (norm_nonneg J) u hu hU G hG hGn

end
end EAS.HomogeneousInterpolation

#print axioms EAS.HomogeneousInterpolation.self_transport_commutator_jacobian_bound
