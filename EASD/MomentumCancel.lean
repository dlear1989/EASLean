import EASD.MomentumPair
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

include hs hd
theorem alignment_cancel {ρ : Pt n → ℝ} {u : Pt n → Pt n} {M V : ℝ}
    (hi : Integrable ρ) (hr : ∀ y, |ρ y| ≤ M)
    (hc : Continuous ρ) (hu : Continuous u) (hv : ∀ y, ‖u y‖ ≤ V) :
    Integrable (fun x => ρ x • physicalAlignment σ ρ u x) ∧
      (∫ x, ρ x • physicalAlignment σ ρ u x) = 0 := by
  have h := pairForce_int hs hd hi hr hc hu hv
  have he (x) : ρ x • physicalAlignment σ ρ u x = ∫ y, pairForce σ ρ u x y := by
    unfold physicalAlignment pairForce
    rw [integral_smul]
  simp_rw [he]
  refine ⟨h.integral_prod_left,?_⟩
  have ha : (∫ x, ∫ y, pairForce σ ρ u x y) = -(∫ x, ∫ y, pairForce σ ρ u x y) := by
    refine (integral_integral_swap (f:=pairForce σ ρ u) h).trans ?_
    rw [← integral_neg]
    apply integral_congr_ae
    filter_upwards with x
    rw [← integral_neg]
    exact integral_congr_ae (Eventually.of_forall fun y => pairForce_swap x y)
  have h2 : (2:ℝ) • (∫ x, ∫ y, pairForce σ ρ u x y) = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp ha
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

end
end EAS.Mild
#print axioms EAS.Mild.alignment_cancel

