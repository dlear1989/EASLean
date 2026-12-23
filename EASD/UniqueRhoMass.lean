import EASD.UniqueRhoBound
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

theorem density_source_mass
    (h : EulerControl σ T K ρ u) (g : EulerControl σ T K r v)
    (d : ∀ t ∈ Icc (0:ℝ) T, PairControl ε (ρ t-r t) (u t-v t)) (j : t ∈ Icc (0:ℝ) T) :
    ∃ G : Pt n → ℝ, Integrable G ∧ (∫ x, G x) ≤ (1+(n:ℝ))*K*ε ∧
      ∀ x, ‖(rhoRate ρ u - rhoRate r v) t x - driftR ((ρ-r) t) (u t) x‖ ≤ G x := by
  have hε := (d t j).pos
  have ha := (g.gradMass t j).1.norm
  have hb := (g.pair t j).int.abs
  refine ⟨fun x => ‖fderiv ℝ (r t) x‖*ε + |r t x| * ((n:ℝ)*ε),
    (ha.mul_const ε).add (hb.mul_const _),?_,?_⟩
  · rw [integral_add (ha.mul_const ε) (hb.mul_const _),integral_mul_const,integral_mul_const]
    exact (add_le_add (mul_le_mul_of_nonneg_right (g.gradMass t j).2 hε)
      (mul_le_mul_of_nonneg_right (g.pair t j).mass (by positivity))).trans (le_of_eq (by ring))
  · intro x
    rw [density_source_eq h g j x]
    exact drift_bound (d t j) ((h.ud t j).sub (g.ud t j)) x

structure EulerRegular (σ T K : ℝ) (ρ : ℝ → Pt n → ℝ) (u : ℝ → Pt n → Pt n)
    : Prop extends EulerControl σ T K ρ u where
  rate : Continuous (rhoRate ρ u).uncurry
  cr : ∀ t ∈ Icc (0:ℝ) T, ContDiff ℝ 1 (ρ t)
  cu : ∀ t ∈ Icc (0:ℝ) T, ContDiff ℝ 1 (u t)

end
end EAS.Mild
#print axioms EAS.Mild.density_source_mass

