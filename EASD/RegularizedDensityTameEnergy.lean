import EASD.RegularizedDensitySources
import EASD.RegularizedDensityGronwall
import EASD.DensityEnergyNorm

open MeasureTheory SobolevSpace SobolevSpace.GraphSpace EAS.MixedSobolev EAS.DataApproximation
open EAS.HomogeneousInterpolation
open scoped ENNReal Sobolev

namespace EAS.HomogeneousEmbedding
noncomputable section

/-- The temporal source term uses the Hm norm of the SAME density, not an
independent norm for its rows. -/
theorem regularized_density_energy_source_sum_from_pde {n m : ℕ}
    (A : Fin n → W^{1,∞}(ℝ^n)) (R : ℝ → W^{m+2,2}(ℝ^n))
    (V : W^{m+2,2}(ℝ^n)) (Q : W^{m,2}(ℝ^n))
    (W : JetIndex n m → Lp ℝ 2 (volume : Measure (Point n)))
    (t ε : ℝ) (hε : 0 ≤ ε) (hR : HasDerivAt R V t)
    (hpde : RegularizedDensityPDE A (R t) V Q ε)
    (hcomm : DensityRowCommutator A (R t) W) :
    deriv (fun s => ∑ a : JetIndex n m, ‖regularizedDensityBaseCLM a (R s)‖ ^ 2) t ≤
      (∑ j : Fin n, ‖(A j).val (singleDerivIndex n j)‖) *
        (∑ a : JetIndex n m, ‖regularizedDensityBaseCLM a (R t)‖ ^ 2) +
      2 * ‖lowerOrderCLM (by omega : m ≤ m+2) (R t)‖ *
        ((∑ a : JetIndex n m, ‖W a‖) + (Fintype.card (JetIndex n m) : ℝ) * ‖Q‖) := by
  let S : W^{m,2}(ℝ^n) := lowerOrderCLM (by omega : m ≤ m+2) (R t)
  have he := regularized_density_energy_from_pde A R V Q W t ε hε hR hpde hcomm
  have hr (a : JetIndex n m) : ‖regularizedDensityBaseCLM a (R t)‖ ≤ ‖S‖ := by
    change ‖wkpBaseCoordinateCLM (lowerOrderCLM (by norm_num : 1 ≤ 2) (regularizedDensityRowCLM a (R t)))‖ ≤ _
    rw [regularizedDensityRow_base]
    exact norm_wordCoordinateCLM_le _ _
  have hs : (∑ a : JetIndex n m, ‖densityRowSource W Q a‖ * ‖regularizedDensityBaseCLM a (R t)‖) ≤
      ‖S‖ * ((∑ a : JetIndex n m, ‖W a‖) + (Fintype.card (JetIndex n m) : ℝ) * ‖Q‖) := by
    calc
      _ ≤ ∑ a : JetIndex n m, ‖densityRowSource W Q a‖ * ‖S‖ :=
        Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (hr a) (norm_nonneg _))
      _ = ‖S‖ * ∑ a : JetIndex n m, ‖densityRowSource W Q a‖ := by rw [← Finset.sum_mul, mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left (densityRowSource_sum_bound W Q) (norm_nonneg _)
  nlinarith only [he, hs]

set_option maxHeartbeats 800000 in
/-- The manuscript density Hm squared-energy estimate, in an explicitly
equivalent ordered-word energy. All source and velocity coefficients are
physical classes; only the zero-order PDE, product identification and temporal
regularity of the regularized solution remain hypotheses. -/
theorem regularized_density_tame_energy_from_pde {n k : ℕ} [NeZero n] (hk : (n : ℝ) < 2 * k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (U : VelocitySpace n (k+2) (Point n))
      (R : ℝ → W^{(k+1)+2,2}(ℝ^n)) (V : W^{(k+1)+2,2}(ℝ^n))
      (Q : W^{k+1,2}(ℝ^n)) (t ε : ℝ), 0 ≤ ε → HasDerivAt R V t →
      baseRepresentative Q =ᵐ[volume] (fun x =>
        baseRepresentative (lowerOrderCLM (by omega : k+1 ≤ (k+1)+2) (R t)) x *
        ∑ j : Fin n, (divergenceCoefficient (by push_cast; linarith : (n : ℝ) < 2 * (k+1 : ℕ)) U j).val.1 x) →
      RegularizedDensityPDE (densityVelocityCoefficients (by push_cast; linarith) U) (R t) V Q ε →
      deriv (fun s => densityJetEnergy (lowerOrderCLM (by omega : k+1 ≤ (k+1)+2) (R s))) t ≤
        C * (weakJacobianSize (by push_cast; linarith : (n : ℝ) < 2 * (k+1 : ℕ)) U *
          densityJetEnergy (lowerOrderCLM (by omega : k+1 ≤ (k+1)+2) (R t)) +
          (densityGradientSize hk (lowerOrderCLM (by omega : k+1 ≤ (k+1)+2) (R t)) +
            ‖densityBoundedClass (by push_cast; linarith : (n : ℝ) < 2 * (k+1 : ℕ))
              (lowerOrderCLM (by omega : k+1 ≤ (k+1)+2) (R t))‖) * topWordEnergy U *
          ‖lowerOrderCLM (by omega : k+1 ≤ (k+1)+2) (R t)‖) := by
  have hm : (n : ℝ) < 2 * (k+1 : ℕ) := by push_cast; linarith
  obtain ⟨CW, hCW, hw⟩ := regularized_density_commutator_estimate (n := n) hk
  obtain ⟨CQ, hCQ, hq⟩ := density_divergence_graph_bound (n := n) (by omega : 0 < k+1) hm
  let N : ℝ := Fintype.card (JetIndex n (k+1))
  let C₀ := CW + N * CQ
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hC₀ : 0 ≤ C₀ := add_nonneg hCW (mul_nonneg hN hCQ)
  refine ⟨1 + 2*C₀, by positivity, fun U R V Q t ε hε hR hQ hpde => ?_⟩
  let S : W^{k+1,2}(ℝ^n) := lowerOrderCLM (by omega : k+1 ≤ (k+1)+2) (R t)
  obtain ⟨W, hcomm, hW⟩ := hw U (R t)
  have hQn := hq S U Q hQ
  have he := regularized_density_energy_source_sum_from_pde (densityVelocityCoefficients hm U)
    R V Q W t ε hε hR hpde hcomm
  simp_rw [regularizedDensityEnergy_eq] at he
  let J := weakJacobianSize hm U
  let g := densityGradientSize hk S
  let b := ‖densityBoundedClass hm S‖
  let B := topWordEnergy U
  have hJ : 0 ≤ J := weakJacobianSize_nonneg hm U
  have hg : 0 ≤ g := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hb : 0 ≤ b := norm_nonneg _
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hsrc : (∑ a : JetIndex n (k+1), ‖W a‖) + N * ‖Q‖ ≤
      C₀ * (J * ‖S‖ + (g+b) * B) := by
    calc
      _ ≤ CW * (J * ‖S‖ + g * B) + N * (CQ * (J * ‖S‖ + b * B)) :=
        add_le_add hW (mul_le_mul_of_nonneg_left hQn hN)
      _ ≤ _ := by
        dsimp only [C₀]
        nlinarith only [mul_nonneg hCW (mul_nonneg hb hB), mul_nonneg (mul_nonneg hN hCQ) (mul_nonneg hg hB)]
  have hE := densityJetEnergy_nonneg S
  have hnorm := norm_sq_le_densityJetEnergy S
  have hdiag := densityVelocityCoefficients_div_bound hm U
  have hmain := add_le_add (mul_le_mul_of_nonneg_right hdiag hE)
    (mul_le_mul_of_nonneg_left hsrc (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (norm_nonneg S)))
  have he' := he.trans hmain
  have hJE := mul_le_mul_of_nonneg_left hnorm hJ
  have htail : 0 ≤ (g+b)*B*‖S‖ := mul_nonneg (mul_nonneg (add_nonneg hg hb) hB) (norm_nonneg S)
  change _ ≤ (1+2*C₀) * (J * densityJetEnergy S + (g+b)*B*‖S‖)
  calc
    _ ≤ J * densityJetEnergy S + 2*‖S‖*(C₀*(J*‖S‖+(g+b)*B)) := he'
    _ = J * densityJetEnergy S + 2*C₀*(J*‖S‖^2+(g+b)*B*‖S‖) := by ring
    _ ≤ J * densityJetEnergy S + 2*C₀*(J*densityJetEnergy S+(g+b)*B*‖S‖) := by
      gcongr
    _ ≤ _ := by nlinarith only [htail]

end
end EAS.HomogeneousEmbedding

#print axioms EAS.HomogeneousEmbedding.regularized_density_energy_source_sum_from_pde
#print axioms EAS.HomogeneousEmbedding.regularized_density_tame_energy_from_pde
