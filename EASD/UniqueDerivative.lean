import EASD.UniqueIncrement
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
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f D : ℝ → Pt n → E} {u : ℝ → Pt n → Pt n}
    {U V L C : ℝ}

theorem gradient_estimate

    (hC : 0 ≤ C) (hV : 0 ≤ V) (hL : 0 ≤ L)
    (hc : Continuous f.uncurry)
    (hb : ∀ t ∈ Icc (0:ℝ) T, ∀ x, ‖f t x‖ ≤ U)
    (hi : ∀ x, f 0 x = 0)
    (hu : ∀ t ∈ Ioo (0:ℝ) T, ∀ x, ‖u t x‖ ≤ U)
    (hx : ∀ t ∈ Ioo (0:ℝ) T, Differentiable ℝ (f t))
    (ht : ∀ t ∈ Ioo (0:ℝ) T, ∀ x, HasDerivAt (fun s => f s x) (D t x) t)
    (hv : ∀ t ∈ Ioo (0:ℝ) T, ∀ x, ‖fderiv ℝ (f t) x‖ ≤ V)
    (hl : ∀ t ∈ Ioo (0:ℝ) T, ∀ x y, ‖u t x - u t y‖ ≤ L*‖x-y‖)
    (he : ∀ t ∈ Ioo (0:ℝ) T, ∀ x y,
      ‖material f D u t x - material f D u t y‖ ≤ C*‖x-y‖) (a : ℝ) (ha : a ∈ Icc (0:ℝ) T) (y : Pt n) :
    ‖fderiv ℝ (f a) y‖ ≤ (C+V*L)*a := by
  let K : ℝ≥0 := ⟨(C+V*L)*a, mul_nonneg (by positivity) ha.1⟩
  have hh : LipschitzWith K (f a) := by
    apply LipschitzWith.of_dist_le_mul
    intro x z
    rw [dist_eq_norm,dist_eq_norm]
    exact inc_estimate hC hV hL hc hb hi hu hx ht hv hl he a ha x z
  exact norm_fderiv_le_of_lipschitz ℝ hh

end
end EAS.Mild
#print axioms EAS.Mild.gradient_estimate

