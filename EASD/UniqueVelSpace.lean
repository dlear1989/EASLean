import EASD.UniquePath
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

variable [NeZero n] {σ : ℝ} {Z : StateSpace n (k+1)} (c : EulerPath σ Z T)

include c in
theorem EulerPath.vel_bounds (hk : (n : ℝ) < 2 * k) :
    ∃ A : ℝ≥0, ∀ t ∈ Icc (0:ℝ) T, ∀ x y,
      ‖c.vel t x - c.vel t y‖ ≤ A*‖x-y‖ ∧
      ‖fderiv ℝ (c.vel t) x - fderiv ℝ (c.vel t) y‖ ≤ A*‖x-y‖ := by
  obtain ⟨H,hH,h⟩ := velocity_derivative_bounds hk
  let M := ‖c.W‖
  have hM : 0 ≤ M := (norm_nonneg _).trans (c.bound ⟨0,left_mem_Icc.mpr c.positive.le⟩)
  let L := Real.sqrt (Fintype.card (Fin (k+2) → Fin n) : ℝ) * M
  have hL : 0 ≤ L := by unfold L; positivity
  let A : ℝ≥0 := ⟨H * (M+L),by positivity⟩
  refine ⟨A,fun t j x y => ?_⟩
  let s : Icc (0:ℝ) T := ⟨t,j⟩
  let U := (c.W s).2
  have hu : ‖U‖ ≤ M := (norm_snd_le _).trans (c.bound s)
  have he : topWordEnergy U ≤ L := topWordEnergy_le_uniform U hM
    (fun a => (norm_le_pi_norm _ a).trans ((norm_snd_le _).trans hu))
  have hb := mul_le_mul_of_nonneg_left (add_le_add ((norm_fst_le U.val).trans hu) he) hH
  have hx := h U _ (c.spaceV t) (c.velocity s)
  have hl : LipschitzWith A (c.vel t) :=
    lipschitzWith_of_nnNorm_fderiv_le ((c.spaceV t).differentiable (by norm_num))
      (fun z => (hx z).1.trans hb)
  have hd : LipschitzWith A (fderiv ℝ (c.vel t)) := by
    have h1 : ContDiff ℝ 1 (fderiv ℝ (c.vel t)) := (c.spaceV t).fderiv_right (by norm_num)
    refine lipschitzWith_of_nnNorm_fderiv_le (h1.differentiable one_ne_zero) ?_
    intro z
    change ‖fderiv ℝ (fderiv ℝ (c.vel t)) z‖ ≤ (A:ℝ)
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact (hx z).2.trans hb
  simpa only [dist_eq_norm] using And.intro (hl.dist_le_mul x y) (hd.dist_le_mul x y)

end
end EAS.Mild
#print axioms EAS.Mild.EulerPath.vel_bounds

