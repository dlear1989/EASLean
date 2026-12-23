import EASD.IntervalDensity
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

open scoped BoundedContinuousFunction
variable (c : EulerPath σ Z T)
include hk
theorem EulerPath.bounded_dvel :
    ∃ f : Icc (0:ℝ) T → (Pt n →ᵇ (Pt n →L[ℝ] Pt n)), Continuous f ∧
      ∀ s, ⇑(f s) = fderiv ℝ (c.vel s) := by
  obtain ⟨B,h⟩ := c.jet_delta hk
  refine bounded_path (X:=Pt n) (A:=B) c.W.continuous.snd ?_ ?_ ?_
  · intro s
    exact (c.spaceV s).continuous_fderiv (by norm_num)
  · intro s
    obtain ⟨C,hb⟩ := c.jet_bounded hk s
    have hu := hb.1
    unfold EulerPath.uJet at hu
    rw [pin_eq c.positive.le s.property] at hu
    exact ⟨C,hu⟩
  · intro t s x
    have hh := (h t s x).1
    unfold EulerPath.uJet at hh
    rw [pin_eq c.positive.le t.property,pin_eq c.positive.le s.property,
      c.atTime_eq t.property,c.atTime_eq s.property] at hh
    exact hh

theorem EulerPath.bounded_ddvel :
    ∃ f : Icc (0:ℝ) T → (@BoundedContinuousFunction (Pt n) (Pt n →L[ℝ] (Pt n →L[ℝ] Pt n)) inferInstance
      (@NormedAddCommGroup.toSeminormedAddCommGroup (Pt n →L[ℝ] (Pt n →L[ℝ] Pt n)) inferInstance).toPseudoMetricSpace), Continuous f ∧
      ∀ s, ⇑(f s) = fderiv ℝ (fderiv ℝ (c.vel s)) := by
  obtain ⟨B,h⟩ := c.jet_delta hk
  refine bounded_path (F:=fun s : Icc (0:ℝ) T => fderiv ℝ (fderiv ℝ (c.vel s))) (A:=B) c.W.continuous.snd ?_ ?_ ?_
  · intro s
    exact ((c.spaceV s).fderiv_right (m:=1) (by norm_num)).continuous_fderiv one_ne_zero
  · intro s
    obtain ⟨C,hb⟩ := c.jet_bounded hk s
    have hu := hb.2
    unfold EulerPath.uJet2 EulerPath.uJet at hu
    rw [pin_eq c.positive.le s.property] at hu
    exact ⟨C,hu⟩
  · intro t s x
    have hh := (h t s x).2
    unfold EulerPath.uJet2 EulerPath.uJet at hh
    rw [pin_eq c.positive.le t.property,pin_eq c.positive.le s.property,
      c.atTime_eq t.property,c.atTime_eq s.property] at hh
    exact hh

end
end EAS.Mild
#print axioms EAS.Mild.EulerPath.bounded_dvel
#print axioms EAS.Mild.EulerPath.bounded_ddvel

