import EASD.UniqueVelocity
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

variable {σ K ε : ℝ} {ρ r : ℝ → Pt n → ℝ} {u v : ℝ → Pt n → Pt n}

theorem PairControl.div {a : Pt n → ℝ} {b : Pt n → Pt n}
    (h : PairControl K a b) (hb : Differentiable ℝ b) (x : Pt n) :
    ‖PDE.divergence b x‖ ≤ (n:ℝ)*K := by
  rw [density_divergence_eq_trace _ _ (hb x),Real.norm_eq_abs]
  exact (densityTraceCLM_bound _).trans (mul_le_mul_of_nonneg_left (h.deriv x) (Nat.cast_nonneg _))

theorem density_source_eq (h : EulerControl σ T K ρ u) (g : EulerControl σ T K r v)
    (j : t ∈ Icc (0:ℝ) T) (x : Pt n) :
    (rhoRate ρ u - rhoRate r v) t x - driftR ((ρ-r) t) (u t) x =
      driftR (r t) (u t-v t) x := by
  simp only [Pi.sub_apply,rhoRate,driftR]
  rw [((h.rd t j x).hasFDerivAt.sub (g.rd t j x).hasFDerivAt).fderiv,sub_apply,
    density_divergence_eq_trace _ _ ((h.ud t j).sub (g.ud t j) x),
    density_divergence_eq_trace _ _ (h.ud t j x),
    density_divergence_eq_trace _ _ (g.ud t j x),
    ((h.ud t j x).hasFDerivAt.sub (g.ud t j x).hasFDerivAt).fderiv,
    map_sub,map_sub]
  ring

theorem drift_bound {a : Pt n → ℝ} {b : Pt n → Pt n} {f : Pt n → ℝ}
    (d : PairControl ε a b) (hb : Differentiable ℝ b) (x : Pt n) :
    ‖driftR f b x‖ ≤ ‖fderiv ℝ f x‖*ε + |f x| *((n:ℝ)*ε) := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_neg,norm_mul,Real.norm_eq_abs (f x)]
  exact add_le_add (((fderiv ℝ f x).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (d.vel x) (norm_nonneg _)))
    (mul_le_mul_of_nonneg_left (d.div hb x) (abs_nonneg _))

end
end EAS.Mild
#print axioms EAS.Mild.PairControl.div
#print axioms EAS.Mild.density_source_eq
#print axioms EAS.Mild.drift_bound

