import EASD.IntervalW11
import EASD.MildDerivativePath
import EASD.NearRepresentatives
open Filter MeasureTheory
open scoped Topology
namespace EAS.DMirror.ClassicalDensityW11
structure Regular {d : ℕ} {T : ℝ} (f : EAS.DMirror.ClassicalInterval.Fields d T) : Prop where
  integrable : ∀ t, Integrable (fun y => ‖f.densityDeriv t y‖)
  continuous_L1 : ∀ t, Tendsto (fun r => ∫ y, ‖f.densityDeriv r y - f.densityDeriv t y‖)
    (𝓝 t) (𝓝 0)


end EAS.DMirror.ClassicalDensityW11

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

open EAS.DMirror
open scoped BoundedContinuousFunction
variable {d : ℕ} {σ : ℝ} {Z : StateSpace (d+1) (k+1)}
    (hk : ((d+1 : ℕ) : ℝ) < 2 * k) (hs : 0 < σ) (hd : σ < (d+1 : ℕ))
    (c : EulerPath σ Z T)

include hk hs hd
theorem EulerPath.regular_solution :
    ∃ b : ClassicalInterval.Solution d T c.positive.le σ,
      c.Matches b.fields ∧ ClassicalDensityW11.Regular b.fields := by
  obtain ⟨b,h⟩ := c.interval_solution hk hs hd
  refine ⟨b,h,?_,?_⟩
  · intro s
    rw [(h s).2.2.1]
    exact (c.grad_mass s.property).1.norm
  · intro s
    simp_rw [fun a => (h a).2.2.1]
    exact c.grad_mass_cont s

end
end EAS.Mild
#print axioms EAS.Mild.EulerPath.regular_solution

