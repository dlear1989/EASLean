import EASD.UniqueVelBound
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

structure EulerControl (σ T K : ℝ) (ρ : ℝ → Pt n → ℝ) (u : ℝ → Pt n → Pt n) : Prop where
  eqn : ClosedEuler σ T ρ u
  rc : Continuous ρ.uncurry
  uc : Continuous u.uncurry
  rd : ∀ t ∈ Icc (0:ℝ) T, Differentiable ℝ (ρ t)
  ud : ∀ t ∈ Icc (0:ℝ) T, Differentiable ℝ (u t)
  pair : ∀ t ∈ Icc (0:ℝ) T, PairControl K (ρ t) (u t)
  grad : ∀ t ∈ Icc (0:ℝ) T, ∀ x, ‖fderiv ℝ (ρ t) x‖ ≤ K
  gradMass : ∀ t ∈ Icc (0:ℝ) T, Integrable (fderiv ℝ (ρ t)) ∧
    (∫ x, ‖fderiv ℝ (ρ t) x‖) ≤ K
  second : ∀ t ∈ Icc (0:ℝ) T, ∀ x y, ‖fderiv ℝ (u t) x - fderiv ℝ (u t) y‖ ≤ K * ‖x-y‖

theorem EulerControl.vel_dt (h : EulerControl σ T K ρ u) (ht : t ∈ Ioo (0:ℝ) T) (x : Pt n) :
    HasDerivAt (fun s => u s x) (velRate σ ρ u t x) t :=
  (h.eqn.velocity t (Ioo_subset_Icc_self ht) x).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

theorem EulerControl.rho_dt (h : EulerControl σ T K ρ u) (ht : t ∈ Ioo (0:ℝ) T) (x : Pt n) :
    HasDerivAt (fun s => ρ s x) (rhoRate ρ u t x) t :=
  (h.eqn.density t (Ioo_subset_Icc_self ht) x).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

end
end EAS.Mild
#print axioms EAS.Mild.EulerControl.vel_dt
#print axioms EAS.Mild.EulerControl.rho_dt

