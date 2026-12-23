import EASD.UniqueTransport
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

variable {R : ℝ}
theorem mass_contraction (hT : 0 < T)
    (hR : 0 ≤ R) (hk : ∀ s : ℝ, 0 < s → ∀ x : Pt n,
      ‖fderiv ℝ (radialCutoff s) x‖ ≤ R * s⁻¹)
    (h : EulerRegular σ T K ρ u) (g : EulerRegular σ T K r v)
    (d : ∀ t ∈ Icc (0:ℝ) T, PairControl ε (ρ t-r t) (u t-v t)) (hi : ρ 0 = r 0) (a : ℝ) (ha : a ∈ Icc (0:ℝ) T) :
    (∫ x, |(ρ a-r a) x|) ≤ (1+3*(n:ℝ)+R)*K*ε*a := by
  have hK := (h.pair a ha).pos
  have hε := (d a ha).pos
  have hz : (0:ℝ) ∈ Icc 0 T := left_mem_Icc.mpr hT.le
  have he := ((density_transport hT.le h g d).norm_lip hT hR hk).dist_le_mul a ha 0 hz
  simp only [Function.comp_apply,pin_eq hT.le ha,pin_eq hT.le hz,Pi.sub_apply,hi,
    sub_self,norm_zero,integral_zero,Real.dist_eq,sub_zero,abs_of_nonneg ha.1,
    Real.norm_eq_abs] at he
  rw [Real.coe_toNNReal _ (by positivity)] at he
  exact (le_abs_self _).trans (he.trans (le_of_eq (by ring)))

end
end EAS.Mild
#print axioms EAS.Mild.mass_contraction

