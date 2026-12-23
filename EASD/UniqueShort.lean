import EASD.UniqueInitial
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

variable [NeZero n] {R : ℝ}

theorem unique_short (hs : 0 < σ) (hd : σ < n) (hT : 0 < T)
    (hR : 0 ≤ R) (hk : ∀ s : ℝ, 0 < s → ∀ x : Pt n,
      ‖fderiv ℝ (radialCutoff s) x‖ ≤ R * s⁻¹)
    (h : EulerRegular σ T K ρ u) (g : EulerRegular σ T K r v)
    (hi : ρ 0 = r 0) (hj : u 0 = v 0)
    (hsmall : uniqueConst n σ K R * T ≤ 1/2)
    (a : ℝ) (ha : a ∈ Icc (0:ℝ) T) : ρ a = r a ∧ u a = v a := by
  have he (i : ℕ) : ∀ t ∈ Icc (0:ℝ) T,
      PairControl ((K+K)*(1/2:ℝ)^i) (ρ t-r t) (u t-v t) := by
    induction i with
    | zero =>
      intro t j
      rw [pow_zero,mul_one]
      exact (h.pair t j).sub (g.pair t j)
    | succ i ih =>
      rw [pow_succ,← mul_assoc,mul_one_div]
      exact pair_contraction hs hd hT hR hk h g ih hi hj hsmall
  exact pair_zero (fun i => he i a ha)

end
end EAS.Mild
#print axioms EAS.Mild.unique_short

