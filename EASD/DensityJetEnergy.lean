import EASD.DensityCommutatorData
import Mathlib.Analysis.InnerProductSpace.Calculus

open MeasureTheory SobolevSpace EAS.MixedSobolev EAS.DataApproximation
open EAS.HomogeneousInterpolation
open scoped ENNReal Sobolev InnerProductSpace

namespace EAS.HomogeneousEmbedding
noncomputable section

/-- The derivative energy in the same ordered-word convention as the density
commutator. It is defined on the actual Hm graph, including order zero. -/
def densityJetEnergy {n m : ℕ} (R : W^{m,2}(ℝ^n)) : ℝ :=
  ∑ a : JetIndex n m, ‖sobolevWordVolumeCLM (jetWord a) R‖ ^ 2

theorem densityJetEnergy_nonneg {n m : ℕ} (R : W^{m,2}(ℝ^n)) : 0 ≤ densityJetEnergy R :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

/-- The finite energy differentiates along an actual Hm-valued time curve.
Time differentiability is explicit and must later follow from the regularized PDE. -/
theorem densityJetEnergy_hasDerivAt {n m : ℕ} (R : ℝ → W^{m,2}(ℝ^n))
    (Rdot : W^{m,2}(ℝ^n)) (t : ℝ) (hR : HasDerivAt R Rdot t) :
    HasDerivAt (fun s => densityJetEnergy (R s))
      (2 * ∑ a : JetIndex n m,
        ⟪sobolevWordVolumeCLM (jetWord a) (R t), sobolevWordVolumeCLM (jetWord a) Rdot⟫_ℝ) t := by
  have ha (a : JetIndex n m) :=
    ((sobolevWordVolumeCLM (jetWord a)).hasFDerivAt.comp_hasDerivAt t hR).norm_sq
  have hs := HasDerivAt.fun_sum (u := Finset.univ) (fun a _ => ha a)
  simpa only [Function.comp_def, Finset.mul_sum, densityJetEnergy] using hs

/-- Cauchy--Schwarz controls the source energy pairing by the already verified
sum of L2 commutator norms. No derivative of the source is assumed. -/
theorem densityJet_source_pairing_bound {n m : ℕ} (R : W^{m,2}(ℝ^n))
    (W : JetIndex n m → Lp ℝ 2 (volume : Measure (Point n))) :
    |∑ a : JetIndex n m, ⟪sobolevWordVolumeCLM (jetWord a) R, W a⟫_ℝ| ≤
      ‖R‖ * ∑ a : JetIndex n m, ‖W a‖ := by
  have hr (a : JetIndex n m) : ‖sobolevWordVolumeCLM (jetWord a) R‖ ≤ ‖R‖ := by
    change ‖wholeSpaceRowCLM 2 (SobolevSpace.GraphSpace.wordCoordinateCLM m (jetWord a) R)‖ ≤ _
    exact (Lp.compMeasurePreservingₗᵢ ℝ id _).norm_map _ |>.le.trans
      (SobolevSpace.GraphSpace.norm_wordCoordinateCLM_le _ R)
  calc
    _ ≤ ∑ a : JetIndex n m, |⟪sobolevWordVolumeCLM (jetWord a) R, W a⟫_ℝ| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a : JetIndex n m, ‖R‖ * ‖W a‖ := Finset.sum_le_sum (fun a _ =>
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hr a) (norm_nonneg _)))
    _ = _ := (Finset.mul_sum _ _ _).symm

/-- Once a regularized solution supplies the energy balance, the derivative
bound follows for the actual Hm time curve. The unresolved transport/diffusion
balance is retained as a named hypothesis, rather than asserted from a PDE. -/
theorem densityJetEnergy_deriv_le_of_balance {n m : ℕ} (R : ℝ → W^{m,2}(ℝ^n))
    (Rdot : W^{m,2}(ℝ^n)) (t A : ℝ)
    (W : JetIndex n m → Lp ℝ 2 (volume : Measure (Point n)))
    (hR : HasDerivAt R Rdot t)
    (hbalance : (∑ a : JetIndex n m,
      ⟪sobolevWordVolumeCLM (jetWord a) (R t), sobolevWordVolumeCLM (jetWord a) Rdot⟫_ℝ) ≤
        A * densityJetEnergy (R t) + |∑ a : JetIndex n m,
          ⟪sobolevWordVolumeCLM (jetWord a) (R t), W a⟫_ℝ|) :
    deriv (fun s => densityJetEnergy (R s)) t ≤
      2 * A * densityJetEnergy (R t) + 2 * ‖R t‖ * ∑ a : JetIndex n m, ‖W a‖ := by
  rw [(densityJetEnergy_hasDerivAt R Rdot t hR).deriv]
  have hs := densityJet_source_pairing_bound (R t) W
  nlinarith only [hbalance, hs]

end
end EAS.HomogeneousEmbedding

#print axioms EAS.HomogeneousEmbedding.densityJetEnergy_hasDerivAt
#print axioms EAS.HomogeneousEmbedding.densityJet_source_pairing_bound
#print axioms EAS.HomogeneousEmbedding.densityJetEnergy_deriv_le_of_balance
