import EASD.LifeRowsCont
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

open SobolevSpace.GraphSpace.DifferenceQuotient
variable (c : EulerPath σ Z T)

include hk
theorem EulerPath.V_lip (t : ℝ) :
    LipschitzWith ⟨c.G t,(c.jet_pos hk t).1⟩ (c.V t) :=
  lipschitzWith_of_nnNorm_fderiv_le ((c.spaceV _).differentiable (by norm_num))
    (fun x => (c.jet_le hk t x).1)

theorem EulerPath.DV_lip (t : ℝ) :
    LipschitzWith ⟨c.H t,(c.jet_pos hk t).2⟩ (c.uJet t) :=
  lipschitzWith_of_nnNorm_fderiv_le
    ((show ContDiff ℝ 1 (c.uJet t) from (c.spaceV _).fderiv_right
      (by norm_num)).differentiable one_ne_zero)
    (fun x => (c.jet_le hk t x).2)

theorem EulerPath.div_lip (t : ℝ) :
    LipschitzWith ⟨(n:ℝ)*c.H t,mul_nonneg (Nat.cast_nonneg _) (c.jet_pos hk t).2⟩
      (PDE.divergence (c.V t)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have he (z) := density_divergence_eq_trace (c.V t) z
    ((c.spaceV _).differentiable (by norm_num) z)
  rw [dist_eq_norm,Real.norm_eq_abs,he,he,← map_sub]
  have hl := (c.DV_lip hk t).dist_le_mul x y
  rw [dist_eq_norm] at hl
  change _ ≤ (n:ℝ)*c.H t*dist x y
  rw [mul_assoc]
  exact (densityTraceCLM_bound _).trans (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _))

omit hk [NeZero n] in
theorem EulerPath.dq_dt (i : Fin n) (h : ℝ) (j : t ∈ Ioo (0:ℝ) T) (x : Pt n) :
    HasDerivAt (fun z => spatialDQ i h (c.R z) x)
      (spatialDQ i h (driftR (c.R t) (c.V t)) x) t := by
  have hd (y) := (c.equations.density t (Ioo_subset_Icc_self j) y).hasDerivAt
    (Icc_mem_nhds j.1 j.2)
  unfold EulerPath.R EulerPath.V
  rw [pin_eq c.positive.le (Ioo_subset_Icc_self j)]
  apply (((hd (x+coordinateStep i h)).sub (hd x)).const_mul h⁻¹).congr_of_eventuallyEq
  filter_upwards [Icc_mem_nhds j.1 j.2] with z hz
  rw [pin_eq c.positive.le hz]
  rfl

end
end EAS.Mild
#print axioms EAS.Mild.EulerPath.V_lip
#print axioms EAS.Mild.EulerPath.DV_lip
#print axioms EAS.Mild.EulerPath.div_lip
#print axioms EAS.Mild.EulerPath.dq_dt

