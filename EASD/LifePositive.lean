import EASD.LifePropagate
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

include hk hs hd
theorem EulerPath.positive_data (c : EulerPath σ Z T) (hp : NonnegativeData Z) :
    c.Nonnegative := by
  obtain ⟨C,_,h⟩ := local_classical_existence hk hs hd
  intro r j x
  let a : Icc (0:ℝ) T := ⟨r,j⟩
  obtain ⟨b⟩ := h (c.W a) (c.propagate hk hs hd hp a).1
  have hj : (a:ℝ)-a ∈ Icc (0:ℝ) (1/(2*C*initialSize (c.W a))) := by
    rw [sub_self]
    exact left_mem_Icc.mpr b.positive.le
  change 0 ≤ c.rho a x
  rw [(c.restart_eq hk hs hd a a b hj).2.1]
  exact b.sign _ hj x

theorem EulerPath.basic_bounds (c : EulerPath σ Z T) (hp : NonnegativeData Z)
    (r : ℝ) (j : r ∈ Icc (0:ℝ) T) :
    (∫ x, c.rho r x) = ‖massClass Z.1‖ ∧
      (∀ x, ‖c.vel r x‖ ≤ ‖Z.2.val.1‖) := by
  have hb := c.propagate hk hs hd hp ⟨r,j⟩
  constructor
  · have hm := (density_L1_representative _ _ (c.density ⟨r,j⟩)).2.trans hb.2.1
    have he : (fun x => |c.rho r x|) = c.rho r :=
      funext fun x => abs_of_nonneg (c.positive_data hk hs hd hp r j x)
    change (∫ x, |c.rho r x|) = _ at hm
    rw [he] at hm
    exact hm
  · exact fun x => (continuous_class_bound _ (c.spaceV r).continuous
      (c.velocity ⟨r,j⟩) x).trans hb.2.2

end
end EAS.Mild
#print axioms EAS.Mild.EulerPath.positive_data
#print axioms EAS.Mild.EulerPath.basic_bounds

