import EASD.LifeSup
import EASD.MildDerivativePath
import EASD.NearRepresentatives
open SobolevSpace.Approximation Filter
open PDE HeatEquation.WholeSpace
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace EAS.MixedSobolev EAS.DataApproximation
open EAS.HomogeneousEmbedding EAS.HomogeneousInterpolation EAS.UniformTime
local notation "Pt" => EAS.MixedSobolev.Point
open scoped ENNReal Sobolev Topology
namespace EAS.Mild
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1100000
variable {n k m : ℕ} {t : ℝ}
open scoped Convolution

open scoped NNReal
variable {T : ℝ}

variable [NeZero n] {σ S L : ℝ} {Z : StateSpace n (k+1)}
    (hk : (n : ℝ) < 2 * k) (hs : 0 < σ) (hd : σ < n)

include hk in
theorem vel_uniform_embedding :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (U : Flow n k) (v : Pt n → Pt n), ContDiff ℝ 2 v →
      ⇑U.val.1 =ᵐ[volume] v → ∀ x,
      ‖fderiv ℝ v x‖ ≤ B*‖U‖ ∧ ‖fderiv ℝ (fderiv ℝ v) x‖ ≤ B*‖U‖ := by
  obtain ⟨H,hH,h⟩ := velocity_derivative_bounds hk
  let A := Real.sqrt (Fintype.card (Fin (k+2) → Fin n) : ℝ)
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  refine ⟨H*(1+A),by positivity,fun U v hv he x => ?_⟩
  have ht : topWordEnergy U ≤ A*‖U‖ := topWordEnergy_le_uniform U (norm_nonneg U)
    (fun a => (norm_le_pi_norm _ a).trans (norm_snd_le _))
  have hb : H*(‖U.val.1‖ + topWordEnergy U) ≤ H*(1+A)*‖U‖ := by
    rw [mul_assoc,add_mul,one_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add (norm_fst_le U.val) ht) hH
  rw [← norm_iteratedFDeriv_one (f:=fderiv ℝ v),norm_iteratedFDeriv_fderiv]
  exact ⟨(h U v hv he x).1.trans hb,(h U v hv he x).2.trans hb⟩

end
end EAS.Mild
#print axioms EAS.Mild.vel_uniform_embedding

