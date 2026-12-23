import EASD.RegularizedDensityCoefficients

open MeasureTheory SobolevSpace SobolevSpace.GraphSpace EAS.MixedSobolev EAS.DataApproximation
open EAS.HomogeneousInterpolation
open scoped ENNReal Sobolev

namespace EAS.HomogeneousEmbedding
noncomputable section

set_option maxHeartbeats 800000 in
/-- The commutator hypothesis of the regularized density equation is supplied
by the original homogeneous velocity and actual density graph. -/
theorem regularized_density_commutator_estimate {n k : ℕ} [NeZero n] (hk : (n : ℝ) < 2 * k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (U : VelocitySpace n (k+2) (Point n))
      (R : W^{(k+1)+2,2}(ℝ^n)),
      ∃ W : JetIndex n (k+1) → Lp ℝ 2 (volume : Measure (Point n)),
        DensityRowCommutator (densityVelocityCoefficients (by push_cast; linarith) U) R W ∧
        (∑ a : JetIndex n (k+1), ‖W a‖) ≤
          C * (weakJacobianSize (by push_cast; linarith : (n : ℝ) < 2 * (k+1 : ℕ)) U *
            ‖lowerOrderCLM (by omega : k+1 ≤ (k+1)+2) R‖ +
            densityGradientSize hk (lowerOrderCLM (by omega : k+1 ≤ (k+1)+2) R) * topWordEnergy U) := by
  obtain ⟨K, hK, hb⟩ := density_commutator_vector_estimate (n := n) hk
  refine ⟨(Fintype.card (JetIndex n (k+1)) : ℝ) * K, mul_nonneg (Nat.cast_nonneg _) hK, fun U R => ?_⟩
  let S : W^{k+1,2}(ℝ^n) := lowerOrderCLM (by omega : k+1 ≤ (k+1)+2) R
  have he (a : JetIndex n (k+1)) := hb U S (jetWord a)
    (by simpa only [jetWord, List.length_ofFn] using Nat.le_of_lt_succ a.1.isLt)
  choose W hw hn using he
  refine ⟨W, ?_, ?_⟩
  · intro a φ
    simp only [densityVelocityCoefficients_base, densityVelocityCoefficients_deriv]
    exact hw a φ
  · calc
      (∑ a : JetIndex n (k+1), ‖W a‖) ≤ ∑ _a : JetIndex n (k+1),
          K * (weakJacobianSize (by push_cast; linarith : (n : ℝ) < 2 * (k+1 : ℕ)) U * ‖S‖ +
            densityGradientSize hk S * topWordEnergy U) := Finset.sum_le_sum (fun a _ => hn a)
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-- The divergence-product estimate applies directly to any Hm density graph;
no W11 membership is needed for this part of the temporal argument. -/
theorem density_divergence_graph_estimate {n m : ℕ} [NeZero n] (hm0 : 0 < m)
    (hm : (n : ℝ) < 2 * m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : W^{m,2}(ℝ^n)) (U : VelocitySpace n (m+1) (Point n)),
      ∃ Q : W^{m,2}(ℝ^n),
        baseRepresentative Q =ᵐ[volume] (fun x => baseRepresentative S x *
          ∑ j : Fin n, (divergenceCoefficient hm U j).val.1 x) ∧
        ‖Q‖ ≤ C * (weakJacobianSize hm U * ‖S‖ + ‖densityBoundedClass hm S‖ * topWordEnergy U) := by
  obtain ⟨C, hC, hb⟩ := exists_density_divergence_Hm_estimate (n := n) hm0 hm
  refine ⟨C, hC, fun S U => ?_⟩
  apply hb S (densityBoundedClass hm S) (densityBoundedClass_ae hm S) U
    (weakJacobianSize hm U) (topWordEnergy U) (weakJacobianSize_nonneg hm U) (Real.sqrt_nonneg _)
    (fun j => weakJacobianSize_coordinate hm U j j)
  intro a
  apply Real.le_sqrt_of_sq_le
  exact Finset.single_le_sum (s := Finset.univ) (fun b _ => sq_nonneg ‖U.val.2 b‖) (Finset.mem_univ a)

/-- The bound is valid for ANY graph of the physical product rho div u.
Uniqueness of weak derivative graphs removes arbitrary choices of Q. -/
theorem density_divergence_graph_bound {n m : ℕ} [NeZero n] (hm0 : 0 < m)
    (hm : (n : ℝ) < 2 * m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : W^{m,2}(ℝ^n)) (U : VelocitySpace n (m+1) (Point n))
      (Q : W^{m,2}(ℝ^n)),
      baseRepresentative Q =ᵐ[volume] (fun x => baseRepresentative S x *
        ∑ j : Fin n, (divergenceCoefficient hm U j).val.1 x) →
      ‖Q‖ ≤ C * (weakJacobianSize hm U * ‖S‖ + ‖densityBoundedClass hm S‖ * topWordEnergy U) := by
  obtain ⟨C, hC, hb⟩ := density_divergence_graph_estimate (n := n) hm0 hm
  refine ⟨C, hC, fun S U Q hQ => ?_⟩
  obtain ⟨Q', hQ', hn⟩ := hb S U
  have he : Q = Q' := by
    apply wkpBaseCoordinateCLM_injective isOpen_univ
    apply Lp.ext
    simpa only [domainMeasure, Measure.restrict_univ, wkpBaseCoordinateCLM_apply, baseRepresentative] using hQ.trans hQ'.symm
  rwa [he]

end
end EAS.HomogeneousEmbedding

#print axioms EAS.HomogeneousEmbedding.regularized_density_commutator_estimate
#print axioms EAS.HomogeneousEmbedding.density_divergence_graph_estimate
#print axioms EAS.HomogeneousEmbedding.density_divergence_graph_bound
