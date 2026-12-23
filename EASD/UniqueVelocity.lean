import EASD.UniqueSlab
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

variable [NeZero n]

theorem velocity_contraction (hs : 0 < σ) (hd : σ < n)
    (h : EulerControl σ T K ρ u) (g : EulerControl σ T K r v)
    (d : ∀ t ∈ Icc (0:ℝ) T, PairControl ε (ρ t-r t) (u t-v t))
    (hi : u 0 = v 0) (a : ℝ) (ha : a ∈ Icc (0:ℝ) T) (x y : Pt n) :
    ‖(u a-v a) x‖ ≤ (forceConst n σ K + K)*ε*a ∧
    ‖(u a-v a) x - (u a-v a) y‖ ≤ (forceConst n σ K + 3*K)*ε*a*‖x-y‖ := by
  let D := velRate σ ρ u - velRate σ r v
  have hK := (h.pair a ha).pos
  have hε := (d a ha).pos
  have hf := forceConst_pos hs hK n
  have hc : Continuous (u-v).uncurry := h.uc.sub g.uc
  have hb (t) (ht : t ∈ Icc (0:ℝ) T) (x) : ‖(u-v) t x‖ ≤ K+K :=
    (norm_sub_le _ _).trans (add_le_add ((h.pair t ht).vel x) ((g.pair t ht).vel x))
  have hz (x) : (u-v) 0 x = 0 := by simp [hi]
  have hu (t) (ht : t ∈ Ioo (0:ℝ) T) (x) : ‖u t x‖ ≤ K+K :=
    ((h.pair t (Ioo_subset_Icc_self ht)).vel x).trans (le_add_of_nonneg_right hK)
  have hx (t) (ht : t ∈ Ioo (0:ℝ) T) : Differentiable ℝ ((u-v) t) :=
    (h.ud t (Ioo_subset_Icc_self ht)).sub (g.ud t (Ioo_subset_Icc_self ht))
  have ht (t) (ht : t ∈ Ioo (0:ℝ) T) (x) :
      HasDerivAt (fun s => (u-v) s x) (D t x) t :=
    (h.vel_dt ht x).sub (g.vel_dt ht x)
  have he (t) (ht : t ∈ Ioo (0:ℝ) T) :=
    let j := Ioo_subset_Icc_self ht
    velocity_material_bounds hs hd (h.ud t j) (g.ud t j) (h.pair t j) (g.pair t j)
      (d t j) (g.second t j)
  constructor
  · rw [← zero_add ((forceConst n σ K + K)*ε*a)]
    exact forced_vector le_rfl (by positivity) hc hb (fun z => by simp [hz]) hu hx ht
      (fun t j z => (he t j z z).1) a ha x
  · rw [show (forceConst n σ K + 3*K)*ε = (forceConst n σ K + 2*K)*ε + ε*K by ring]
    exact inc_estimate (by positivity) hε hK hc hb hz hu hx ht
      (fun t j => (d t (Ioo_subset_Icc_self j)).deriv)
      (fun t j => (h.pair t (Ioo_subset_Icc_self j)).lip)
      (fun t j z w => (he t j z w).2) a ha x y

end
end EAS.Mild
#print axioms EAS.Mild.velocity_contraction

