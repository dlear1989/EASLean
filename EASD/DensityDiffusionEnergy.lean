import EASD.DensityTransportEnergy
import PDE.Spaces.Sobolev.Calculus.IntegrationByParts.LaplacianH10
import PDE.Spaces.Sobolev.Boundary.ZeroTrace.FiniteExponent

open MeasureTheory SobolevSpace SobolevSpace.GraphSpace EAS.MixedSobolev
open scoped ENNReal Sobolev InnerProductSpace

namespace EAS.HomogeneousEmbedding
noncomputable section

/-- The actual L2 Laplacian is dissipative on whole-space H2 data, by
PDEAtlas's integration by parts and whole-space H1 zero-boundary density. -/
theorem density_diffusion_energy_identity {n : ℕ} (U : W^{2,2}(ℝ^n)) :
    let Z : W^{1,2}(ℝ^n) := lowerOrderCLM (by norm_num : 1 ≤ 2) U
    ⟪wkpLaplacianCLM U, wkpBaseCoordinateCLM Z⟫_ℝ =
      -∑ j : Fin n, ‖wkpCoordinateCLM (singleDerivIndex n j) Z‖ ^ 2 := by
  let Z : W^{1,2}(ℝ^n) := lowerOrderCLM (by norm_num : 1 ≤ 2) U
  have hZ : Z ∈ (h10SubmoduleOn (n := n) (Ω := Set.univ)).toSubmodule := by
    simpa [h10SubmoduleOn] using wkpSpace_mem_Wkp0_univ (by norm_num) Z
  have he := sum_inner_gradient_eq_neg_inner_laplacian U ⟨Z, hZ⟩
  change (∑ j : Fin n, ⟪wkpCoordinateCLM (singleDerivIndex n j) Z,
      wkpCoordinateCLM (singleDerivIndex n j) Z⟫_ℝ) =
        -⟪wkpLaplacianCLM U, wkpBaseCoordinateCLM Z⟫_ℝ at he
  simp only [real_inner_self_eq_norm_sq] at he
  dsimp only
  linarith only [he]

theorem density_diffusion_energy_nonpos {n : ℕ} (U : W^{2,2}(ℝ^n))
    (ε : ℝ) (hε : 0 ≤ ε) :
    ε * ⟪wkpLaplacianCLM U,
      wkpBaseCoordinateCLM (lowerOrderCLM (by norm_num : 1 ≤ 2) U)⟫_ℝ ≤ 0 := by
  rw [density_diffusion_energy_identity]
  exact mul_nonpos_of_nonneg_of_nonpos hε (neg_nonpos.mpr (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))

/-- A differentiated regularized density row obeys the energy bound as soon
as it satisfies the actual L2 transport-diffusion-source equation. The equation
is explicit; the energetic inequality is deduced rather than assumed. -/
theorem density_row_energy_le_of_equation {n : ℕ} (A : Fin n → W^{1,∞}(ℝ^n))
    (U : W^{2,2}(ℝ^n)) (V F : DerivLp n 2 Set.univ) (ε : ℝ) (hε : 0 ≤ ε)
    (heq : V = -(∑ j : Fin n, (A j).val (baseIndex n 1) •
      (lowerOrderCLM (by norm_num : 1 ≤ 2) U).val (singleDerivIndex n j)) +
        ε • wkpLaplacianCLM U + F) :
    let Z : W^{1,2}(ℝ^n) := lowerOrderCLM (by norm_num : 1 ≤ 2) U
    2 * ⟪V, wkpBaseCoordinateCLM Z⟫_ℝ ≤
      (∑ j : Fin n, ‖(A j).val (singleDerivIndex n j)‖) * ‖wkpBaseCoordinateCLM Z‖ ^ 2 +
        2 * ‖F‖ * ‖wkpBaseCoordinateCLM Z‖ := by
  let Z : W^{1,2}(ℝ^n) := lowerOrderCLM (by norm_num : 1 ≤ 2) U
  have ht := density_transport_energy_le A Z
  have hd := density_diffusion_energy_nonpos U ε hε
  have hf := (real_inner_le_norm F (wkpBaseCoordinateCLM Z))
  dsimp only at ht ⊢
  rw [heq, inner_add_left, inner_add_left, real_inner_smul_left]
  simp only [Z, wkpBaseCoordinateCLM_apply] at ht hd hf ⊢
  nlinarith only [ht, hd, hf]

/-- Time differentiation of an actual L2 density row combined with the
transport-diffusion equation gives the temporal energy estimate. -/
theorem density_row_temporal_energy_le {n : ℕ} (A : Fin n → W^{1,∞}(ℝ^n))
    (U : W^{2,2}(ℝ^n)) (X : ℝ → DerivLp n 2 Set.univ)
    (V F : DerivLp n 2 Set.univ) (t ε : ℝ) (hε : 0 ≤ ε)
    (hX : HasDerivAt X V t)
    (hbase : X t = wkpBaseCoordinateCLM (lowerOrderCLM (by norm_num : 1 ≤ 2) U))
    (heq : V = -(∑ j : Fin n, (A j).val (baseIndex n 1) •
      (lowerOrderCLM (by norm_num : 1 ≤ 2) U).val (singleDerivIndex n j)) +
        ε • wkpLaplacianCLM U + F) :
    deriv (fun s => ‖X s‖ ^ 2) t ≤
      (∑ j : Fin n, ‖(A j).val (singleDerivIndex n j)‖) * ‖X t‖ ^ 2 + 2 * ‖F‖ * ‖X t‖ := by
  rw [hX.norm_sq.deriv, real_inner_comm V (X t), hbase]
  exact density_row_energy_le_of_equation A U V F ε hε heq

end
end EAS.HomogeneousEmbedding

#print axioms EAS.HomogeneousEmbedding.density_diffusion_energy_identity
#print axioms EAS.HomogeneousEmbedding.density_diffusion_energy_nonpos
#print axioms EAS.HomogeneousEmbedding.density_row_energy_le_of_equation
#print axioms EAS.HomogeneousEmbedding.density_row_temporal_energy_le
