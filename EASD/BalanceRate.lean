import EASD.BalanceCut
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

def window (j : ℕ) (f : Pt n → ℝ) := ∫ x, radialCutoff ((j:ℝ)+1) x * f x

theorem balance_rate {q D F : Pt n → ℝ} {u : Pt n → Pt n} {V K N B : ℝ}
    (hq : ContDiff ℝ 1 q) (hu : ContDiff ℝ 1 u) (hd : Continuous D)
    (hi : Integrable q) (hf : Integrable F)
    (he : ∀ x, D x = driftR q u x + F x)
    (hv : ∀ x, ‖u x‖ ≤ V) (hn : (∫ x, ‖q x‖) ≤ N) (hb : (∫ x, ‖F x‖) ≤ B)
    (hK : 0 ≤ K) (hk : ∀ R : ℝ, 0 < R → ∀ x : Pt n,
      ‖fderiv ℝ (radialCutoff R) x‖ ≤ K * R⁻¹) :
    (∀ j, ‖window j D‖ ≤ N * (K * V) + B) ∧
      Tendsto (fun j => window j D) atTop (𝓝 (∫ x, F x)) := by
  have hV := (norm_nonneg _).trans (hv 0)
  have hN := (integral_nonneg (fun x => norm_nonneg (q x))).trans hn
  have h (j : ℕ) : ‖window j D - window j F‖ ≤ N * (K*((j:ℝ)+1)⁻¹*V) := by
    have hj : 0 < (j:ℝ)+1 := by positivity
    exact (balance_cut hq hu hd hi hf he ((radialCutoff_contDiff _).of_le (by simp))
      (radialCutoff_hasCompactSupport hj) (radial_norm _) (hk _ hj) hv).trans
        (mul_le_mul_of_nonneg_right hn (by positivity))
  constructor
  · intro j
    have hF : ‖window j F‖ ≤ B := by
      refine (norm_integral_le_of_norm_le hf.norm ?_).trans hb
      filter_upwards with x
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (radial_norm _ x)
    refine (norm_le_norm_sub_add _ (window j F)).trans (add_le_add ((h j).trans ?_) hF)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right hK (inv_le_one_of_one_le₀ (by simp))) hV) hN
  · have h0 : Tendsto (fun j : ℕ => N * (K*((j:ℝ)+1)⁻¹*V)) atTop (𝓝 0) := by
      have hy : Tendsto (fun j : ℕ => (j:ℝ)+1) atTop atTop :=
        tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
      simpa using (((hy.inv_tendsto_atTop.const_mul K).mul_const V).const_mul N)
    have hz := squeeze_zero_norm h h0
    simpa only [sub_add_cancel,zero_add] using hz.add
      (show Tendsto (fun j => window j F) atTop (𝓝 (∫ x, F x)) from
        PDE.Analysis.tendsto_integral_radialCutoff_mul hf)

end
end EAS.Mild
#print axioms EAS.Mild.balance_rate

