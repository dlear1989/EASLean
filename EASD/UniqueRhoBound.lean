import EASD.UniqueRhoRate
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

theorem density_material_bound
    (h : EulerControl σ T K ρ u) (g : EulerControl σ T K r v)
    (d : ∀ t ∈ Icc (0:ℝ) T, PairControl ε (ρ t-r t) (u t-v t)) (j : t ∈ Icc (0:ℝ) T) (x : Pt n) :
    ‖material (ρ-r) (rhoRate ρ u - rhoRate r v) u t x‖ ≤
      (1+2*(n:ℝ))*K*ε := by
  have he : material (ρ-r) (rhoRate ρ u - rhoRate r v) u t x =
      driftR (r t) (u t-v t) x - (ρ t-r t) x * PDE.divergence (u t) x := by
    rw [← density_source_eq h g j x]
    unfold material driftR
    simp only [Pi.sub_apply]
    ring
  have hK := (g.pair t j).pos
  have hε := (d t j).pos
  have ha := (drift_bound (f:=r t) (d t j) ((h.ud t j).sub (g.ud t j)) x).trans
    (add_le_add (mul_le_mul_of_nonneg_right (g.grad t j x) hε)
      (mul_le_mul_of_nonneg_right ((g.pair t j).rho x) (by positivity)))
  rw [he]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,Real.norm_eq_abs ((ρ t-r t) x)]
  exact (add_le_add ha (mul_le_mul ((d t j).rho x)
    ((h.pair t j).div (h.ud t j) x) (norm_nonneg _) hε)).trans (le_of_eq (by ring))

theorem density_contraction
    (h : EulerControl σ T K ρ u) (g : EulerControl σ T K r v)
    (d : ∀ t ∈ Icc (0:ℝ) T, PairControl ε (ρ t-r t) (u t-v t)) (hi : ρ 0 = r 0)
    (a : ℝ) (ha : a ∈ Icc (0:ℝ) T) (x : Pt n) :
    |(ρ a-r a) x| ≤ (1+2*(n:ℝ))*K*ε*a := by
  have hK := (h.pair a ha).pos
  have hε := (d a ha).pos
  rw [← Real.norm_eq_abs,← zero_add ((1+2*(n:ℝ))*K*ε*a)]
  refine forced_vector (f:=ρ-r) (D:=rhoRate ρ u - rhoRate r v) (u:=u)
    (M:=ε) (U:=K) le_rfl (by positivity) (h.rc.sub g.rc)
    (fun t j y => by rw [Real.norm_eq_abs]; exact (d t j).rho y)
    (fun y => by simp [hi]) (fun t j => (h.pair t (Ioo_subset_Icc_self j)).vel)
    (fun t j => (h.rd t (Ioo_subset_Icc_self j)).sub (g.rd t (Ioo_subset_Icc_self j)))
    (fun t j y => (h.rho_dt j y).sub (g.rho_dt j y))
    (fun t j y => density_material_bound h g d (Ioo_subset_Icc_self j) y) a ha x

end
end EAS.Mild
#print axioms EAS.Mild.density_material_bound
#print axioms EAS.Mild.density_contraction

