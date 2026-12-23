import EASD.UniqueSplit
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

variable {σ K ε : ℝ} {ρ r : Pt n → ℝ} {u v : Pt n → Pt n}

/-- Joint bounds for one signed density and one velocity at a fixed time. -/
structure PairControl (K : ℝ) (ρ : Pt n → ℝ) (u : Pt n → Pt n) : Prop where
  pos : 0 ≤ K
  int : Integrable ρ
  rho : ∀ y, |ρ y| ≤ K
  mass : (∫ y, |ρ y|) ≤ K
  vel : ∀ y, ‖u y‖ ≤ K
  lip : ∀ x y, ‖u x - u y‖ ≤ K * ‖x-y‖

theorem PairControl.lipschitz (h : PairControl K ρ u) :
    LipschitzWith ⟨K,h.pos⟩ u := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm,dist_eq_norm]
  exact h.lip x y

def forceConst (n : ℕ) (σ K : ℝ) :=
  4*(σ+1)*((∫ z : Pt n, nearKernel σ z)+1)*K

theorem near_mass_pos (n : ℕ) (σ : ℝ) : 0 ≤ ∫ z : Pt n, nearKernel σ z :=
  integral_nonneg (indicator_nonneg (fun _ _ => Real.rpow_nonneg (norm_nonneg _) _))

theorem forceConst_pos (hs : 0 < σ) (hK : 0 ≤ K) (n : ℕ) :
    0 ≤ forceConst n σ K := by
  have := near_mass_pos n σ
  unfold forceConst
  positivity

theorem cross_force [NeZero n] (hs : 0 < σ) (hd : σ < n)
    (h : PairControl K ρ u) (g : PairControl ε r v) (x y : Pt n) :
    ‖physicalAlignment σ ρ v x‖ ≤ forceConst n σ K * ε / 2 ∧
    ‖physicalAlignment σ ρ v x - physicalAlignment σ ρ v y‖ ≤
      forceConst n σ K * ε / 2 * ‖x-y‖ := by
  let I := ∫ z : Pt n, nearKernel σ z
  have hI : 0 ≤ I := near_mass_pos n σ
  have hK := h.pos
  have hε := g.pos
  have hb : kernelSize σ K ρ ≤ K*(I+1) := by
    rw [mul_add,mul_one]
    exact add_le_add le_rfl h.mass
  constructor
  · refine (alignment_zero hs hd h.int h.rho g.lipschitz.continuous g.vel x).2.trans
      ((mul_le_mul_of_nonneg_right hb (show 0 ≤ 2*ε by positivity)).trans ?_)
    change K*(I+1)*(2*ε) ≤ 4*(σ+1)*(I+1)*K*ε/2
    nlinarith [show 0 ≤ σ*(I+1)*K*ε by positivity]
  · refine (alignment_first hs hd h.int h.rho g.lipschitz g.vel x y).trans ?_
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    change 2*(σ+1)*kernelSize σ K ρ*ε ≤ 4*(σ+1)*(I+1)*K*ε/2
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 2*(σ+1))) hε).trans
      (le_of_eq (by ring))

end
end EAS.Mild
#print axioms EAS.Mild.PairControl.lipschitz
#print axioms EAS.Mild.near_mass_pos
#print axioms EAS.Mild.forceConst_pos
#print axioms EAS.Mild.cross_force

