import EASD.DensityJetEnergy
import PDE.Spaces.Sobolev.Calculus.Product.IntegrationByParts

open MeasureTheory SobolevSpace SobolevSpace.GraphSpace EAS.MixedSobolev
open scoped ENNReal Sobolev InnerProductSpace

namespace EAS.HomogeneousEmbedding
noncomputable section

/-- The spatial transport contribution to density energy is controlled by
coefficient derivatives only. PDEAtlas supplies integration by parts on the
whole space for arbitrary H1 fields; compact support is not assumed. -/
theorem density_transport_energy_le {n : ℕ} (A : Fin n → W^{1,∞}(ℝ^n)) (Z : W^{1,2}(ℝ^n)) :
    let z := Z.val (baseIndex n 1)
    let drift := -(∑ j : Fin n, (A j).val (baseIndex n 1) • Z.val (singleDerivIndex n j))
    ⟪drift, z⟫_ℝ ≤ (1/2 : ℝ) * (∑ j : Fin n, ‖(A j).val (singleDerivIndex n j)‖) * ‖z‖ ^ 2 := by
  classical
  dsimp only
  have hj (j : Fin n) :
      -⟪(A j).val (baseIndex n 1) • Z.val (singleDerivIndex n j), Z.val (baseIndex n 1)⟫_ℝ ≤
        (1/2 : ℝ) * ‖(A j).val (singleDerivIndex n j)‖ * ‖Z.val (baseIndex n 1)‖ ^ 2 := by
    have he := inner_mul_deriv_add_inner_mul_deriv_univ (A j) j Z Z
    have hn : |⟪(A j).val (singleDerivIndex n j) • Z.val (baseIndex n 1), Z.val (baseIndex n 1)⟫_ℝ| ≤
        ‖(A j).val (singleDerivIndex n j)‖ * ‖Z.val (baseIndex n 1)‖ ^ 2 := by
      calc
        _ ≤ ‖((A j).val (singleDerivIndex n j) • Z.val (baseIndex n 1) : DerivLp n 2 Set.univ)‖ *
            ‖Z.val (baseIndex n 1)‖ := abs_real_inner_le_norm _ _
        _ ≤ (‖(A j).val (singleDerivIndex n j)‖ * ‖Z.val (baseIndex n 1)‖) * ‖Z.val (baseIndex n 1)‖ :=
          mul_le_mul_of_nonneg_right (Lp.norm_smul_le _ _) (norm_nonneg _)
        _ = _ := by ring
    have hl := le_abs_self ⟪(A j).val (singleDerivIndex n j) • Z.val (baseIndex n 1), Z.val (baseIndex n 1)⟫_ℝ
    nlinarith only [he, hn, hl]
  calc
    _ = ∑ j : Fin n, -⟪(A j).val (baseIndex n 1) • Z.val (singleDerivIndex n j), Z.val (baseIndex n 1)⟫_ℝ := by
      simp only [inner_neg_left, sum_inner, Finset.sum_neg_distrib]
    _ ≤ ∑ j : Fin n, (1/2 : ℝ) * ‖(A j).val (singleDerivIndex n j)‖ * ‖Z.val (baseIndex n 1)‖ ^ 2 :=
      Finset.sum_le_sum (fun j _ => hj j)
    _ = _ := by rw [← Finset.sum_mul, ← Finset.mul_sum]

end
end EAS.HomogeneousEmbedding

#print axioms EAS.HomogeneousEmbedding.density_transport_energy_le
