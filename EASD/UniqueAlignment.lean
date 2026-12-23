import EASD.UniqueIntegrand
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

variable {σ M V : ℝ} {u : Pt n → Pt n} {ρ : Pt n → ℝ}

variable [NeZero n] {A : ℝ≥0}
def kernelSize (σ M : ℝ) (ρ : Pt n → ℝ) :=
  M * (∫ y : Pt n, nearKernel σ y) + ∫ y, |ρ y|

theorem kernelMass_int (hd : σ < n) (hi : Integrable ρ) (M : ℝ) (x : Pt n) :
    Integrable (kernelMass σ M ρ x) ∧ (∫ y, kernelMass σ M ρ x y) = kernelSize σ M ρ := by
  have hh := ((nearKernel_integrable hd).comp_sub_left x).const_mul M
  refine ⟨hh.add hi.abs,?_⟩
  unfold kernelMass kernelSize
  rw [integral_add hh hi.abs,integral_const_mul,integral_sub_left_eq_self]

theorem alignment_first (hs : 0 < σ) (hd : σ < n) (hi : Integrable ρ)
    (hr : ∀ y, |ρ y| ≤ M) (hu : LipschitzWith A u) (hv : ∀ y, ‖u y‖ ≤ V) (x z : Pt n) :
    ‖physicalAlignment σ ρ u x - physicalAlignment σ ρ u z‖ ≤
      (2*(σ+1)*kernelSize σ M ρ*A) * ‖x-z‖ := by
  have ha (s) := (alignment_zero hs hd hi hr hu.continuous hv s).1
  have hb (s) := kernelMass_int hd hi M s
  unfold physicalAlignment
  rw [← integral_sub (ha x) (ha z)]
  have he := norm_integral_le_of_norm_le (((hb x).1.add (hb z).1).const_mul
    ((σ+1)*A*‖x-z‖)) (gap_majorant hs hu hr x z)
  simp only [Pi.add_apply,integral_const_mul,integral_add (hb x).1 (hb z).1,
    (hb x).2,(hb z).2] at he
  exact he.trans (le_of_eq (by ring))

end
end EAS.Mild
#print axioms EAS.Mild.kernelMass_int
#print axioms EAS.Mild.alignment_first

