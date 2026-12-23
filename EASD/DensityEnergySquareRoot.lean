import EASD.PhysicalDensityGronwall

open MeasureTheory SobolevSpace SobolevSpace.GraphSpace EAS.MixedSobolev EAS.DataApproximation
open EAS.HomogeneousInterpolation
open scoped ENNReal Sobolev

namespace EAS.HomogeneousEmbedding
noncomputable section

/-- The positive-delta argument for a squared energy. No division by the
possibly vanishing energy or its square root occurs. -/
theorem sqrt_energy_deriv_le {E : ℝ → ℝ} {e t δ A B : ℝ}
    (hd : HasDerivAt E e t) (hE : 0 ≤ E t) (hδ : 0 < δ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (he : e ≤ 2*A*E t + 2*B*Real.sqrt (E t)) :
    deriv (fun s => Real.sqrt (E s + δ^2)) t ≤ A*Real.sqrt (E t)+B := by
  have hp : 0 < E t + δ^2 := by nlinarith only [hE, sq_pos_of_pos hδ]
  have hs : 0 < Real.sqrt (E t + δ^2) := Real.sqrt_pos.2 hp
  have hr : Real.sqrt (E t) ≤ Real.sqrt (E t + δ^2) := Real.sqrt_le_sqrt (by nlinarith only [sq_nonneg δ])
  have hd' := (hd.add_const (δ^2)).sqrt (ne_of_gt hp)
  rw [hd'.deriv]
  apply (div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) hs)).2
  have heq : Real.sqrt (E t) ^ 2 = E t := Real.sq_sqrt hE
  have hf : 0 ≤ A*Real.sqrt (E t)+B := add_nonneg (mul_nonneg hA (Real.sqrt_nonneg _)) hB
  have hm := mul_le_mul_of_nonneg_right hr hf
  have heqA := congrArg (fun q : ℝ => A*q) heq
  nlinarith only [he, heqA, hm]

/-- The actual density energy satisfies the positive-delta norm estimate of
the manuscript. The energy convention is equivalent to Hm, explicitly above. -/
theorem physical_density_sqrt_energy_deriv_le {n k : ℕ} [NeZero n] (hk : (n : ℝ) < 2 * k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (U : VelocitySpace n (k+2) (Point n))
      (R : ℝ → W^{(k+1)+2,2}(ℝ^n)) (V : W^{(k+1)+2,2}(ℝ^n))
      (Q : W^{k+1,2}(ℝ^n)) (t ε δ : ℝ), 0 ≤ ε → 0 < δ → HasDerivAt R V t →
      DensityDivergenceProduct (by push_cast; linarith : (n : ℝ) < 2 * (k+1 : ℕ)) U
        (lowerOrderCLM (by omega : k+1 ≤ (k+1)+2) (R t)) Q →
      RegularizedDensityPDE (densityVelocityCoefficients (by push_cast; linarith) U) (R t) V Q ε →
      deriv (fun s => Real.sqrt (densityJetEnergy
        (lowerOrderCLM (by omega : k+1 ≤ (k+1)+2) (R s)) + δ^2)) t ≤
        C * (weakJacobianSize (by push_cast; linarith : (n : ℝ) < 2 * (k+1 : ℕ)) U *
          Real.sqrt (densityJetEnergy (lowerOrderCLM (by omega : k+1 ≤ (k+1)+2) (R t))) +
          (densityGradientSize hk (lowerOrderCLM (by omega : k+1 ≤ (k+1)+2) (R t)) +
            ‖densityBoundedClass (by push_cast; linarith : (n : ℝ) < 2 * (k+1 : ℕ))
              (lowerOrderCLM (by omega : k+1 ≤ (k+1)+2) (R t))‖) * topWordEnergy U) := by
  have hm : (n : ℝ) < 2 * (k+1 : ℕ) := by push_cast; linarith
  obtain ⟨C, hC, hb⟩ := regularized_density_tame_energy_from_pde (n := n) hk
  refine ⟨C, hC, fun U R V Q t ε δ hε hδ hR hQ hpde => ?_⟩
  let L : W^{(k+1)+2,2}(ℝ^n) →L[ℝ] W^{k+1,2}(ℝ^n) := lowerOrderCLM (by omega)
  let S : ℝ → W^{k+1,2}(ℝ^n) := fun s => L (R s)
  let E : ℝ → ℝ := fun s => densityJetEnergy (S s)
  let J := weakJacobianSize hm U
  let D := (densityGradientSize hk (S t) + ‖densityBoundedClass hm (S t)‖) * topWordEnergy U
  have hE : 0 ≤ E t := densityJetEnergy_nonneg _
  have hJ : 0 ≤ J := weakJacobianSize_nonneg hm U
  have hD : 0 ≤ D := mul_nonneg (add_nonneg (Finset.sum_nonneg (fun _ _ => norm_nonneg _)) (norm_nonneg _)) (Real.sqrt_nonneg _)
  have hn : ‖S t‖ ≤ Real.sqrt (E t) := Real.le_sqrt_of_sq_le (norm_sq_le_densityJetEnergy _)
  have hd := densityJetEnergy_hasDerivAt S (L V) t (L.hasFDerivAt.comp_hasDerivAt t hR)
  have he := hb U R V Q t ε hε hR hQ hpde
  have he' : deriv E t ≤ 2*(C*J)*E t + 2*(C*D)*Real.sqrt (E t) := by
    have hmul := mul_le_mul_of_nonneg_left hn (mul_nonneg hC hD)
    have hzero := mul_nonneg hC (add_nonneg (mul_nonneg hJ hE) (mul_nonneg hD (Real.sqrt_nonneg (E t))))
    change deriv E t ≤ C*(J*E t+D*‖S t‖) at he
    nlinarith only [he, hmul, hzero]
  have hh := sqrt_energy_deriv_le hd hE hδ (mul_nonneg hC hJ) (mul_nonneg hC hD)
    (by rwa [← hd.deriv])
  change deriv (fun s => Real.sqrt (E s+δ^2)) t ≤ C*(J*Real.sqrt (E t)+D)
  convert hh using 1; ring

end
end EAS.HomogeneousEmbedding

#print axioms EAS.HomogeneousEmbedding.sqrt_energy_deriv_le
#print axioms EAS.HomogeneousEmbedding.physical_density_sqrt_energy_deriv_le
