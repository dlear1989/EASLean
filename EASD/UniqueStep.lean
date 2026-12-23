import EASD.UniqueMass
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

def uniqueConst (n : ℕ) (σ K R : ℝ) :=
  forceConst n σ K + (4+3*(n:ℝ)+R)*K

variable [NeZero n] {R : ℝ}
theorem pair_contraction (hs : 0 < σ) (hd : σ < n) (hT : 0 < T)
    (hR : 0 ≤ R) (hk : ∀ s : ℝ, 0 < s → ∀ x : Pt n,
      ‖fderiv ℝ (radialCutoff s) x‖ ≤ R * s⁻¹)
    (h : EulerRegular σ T K ρ u) (g : EulerRegular σ T K r v)
    (d : ∀ t ∈ Icc (0:ℝ) T, PairControl ε (ρ t-r t) (u t-v t)) (hi : ρ 0 = r 0) (hj : u 0 = v 0)
    (hsmall : uniqueConst n σ K R * T ≤ 1/2)
    (a : ℝ) (ha : a ∈ Icc (0:ℝ) T) : PairControl (ε/2) (ρ a-r a) (u a-v a) := by
  have hK := (h.pair a ha).pos
  have hε := (d a ha).pos
  have hf := forceConst_pos hs hK n
  have hN : 0 ≤ (n:ℝ)*K := by positivity
  have hRK : 0 ≤ R*K := by positivity
  have he (c : ℝ) (hc : c ≤ uniqueConst n σ K R) : c*ε*a ≤ ε/2 := by
    have hu : 0 ≤ uniqueConst n σ K R := by unfold uniqueConst; positivity
    have hb := (mul_le_mul hc ha.2 ha.1 hu).trans hsmall
    nlinarith [mul_le_mul_of_nonneg_right hb hε]
  have hv := velocity_contraction hs hd h.toEulerControl g.toEulerControl d hj a ha
  refine ⟨by positivity,(d a ha).int,?_,?_,?_,?_⟩
  · intro x
    exact (density_contraction h.toEulerControl g.toEulerControl d hi a ha x).trans
      (he _ (by unfold uniqueConst; linarith))
  · exact (mass_contraction hT hR hk h g d hi a ha).trans (he _ (by unfold uniqueConst; linarith))
  · intro x
    exact (hv x x).1.trans (he _ (by unfold uniqueConst; linarith))
  · intro x y
    exact (hv x y).2.trans (mul_le_mul_of_nonneg_right
      (he _ (by unfold uniqueConst; linarith)) (norm_nonneg _))

end
end EAS.Mild
#print axioms EAS.Mild.pair_contraction

