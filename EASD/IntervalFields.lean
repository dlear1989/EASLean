import EASD.IntervalJets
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

open EAS.DMirror
open scoped BoundedContinuousFunction
variable {d : ℕ} {σ : ℝ} {Z : StateSpace (d+1) (k+1)}
    (hk : ((d+1 : ℕ) : ℝ) < 2 * k) (hs : 0 < σ) (hd : σ < (d+1 : ℕ))
    (c : EulerPath σ Z T)

def EulerPath.Matches (f : ClassicalInterval.Fields d T) :=
  ∀ s, ⇑(f.density s) = c.rho s ∧ ⇑(f.velocity s) = c.vel s ∧
    ⇑(f.densityDeriv s) = fderiv ℝ (c.rho s) ∧
    ⇑(f.velocityDeriv s) = fderiv ℝ (c.vel s) ∧
    ⇑(f.velocitySecond s) = fderiv ℝ (fderiv ℝ (c.vel s))

include hk
theorem EulerPath.interval_fields :
    ∃ f : ClassicalInterval.Fields d T, c.Matches f := by
  obtain ⟨r,hr,er⟩ := c.bounded_rho hk
  obtain ⟨v,hv,ev⟩ := c.bounded_vel
  obtain ⟨p,hp,ep⟩ := c.bounded_drho hk
  obtain ⟨g,hg,eg⟩ := c.bounded_dvel hk
  obtain ⟨h,hh,eh⟩ := c.bounded_ddvel hk
  refine ⟨⟨r,p,v,g,h,hr,hp,hv,hg,hh,?_,?_,?_,?_,?_⟩,fun s => ⟨er s,ev s,ep s,eg s,eh s⟩⟩
  · intro s
    rw [er]
    exact (density_L1_representative _ _ (c.density s)).1
  · intro s
    simp_rw [er]
    exact c.mass_cont s
  · intro s x
    rw [er,ep]
    exact ((c.spaceR s).differentiable one_ne_zero x).hasFDerivAt
  · intro s x
    rw [ev,eg]
    exact ((c.spaceV s).differentiable (by norm_num) x).hasFDerivAt
  · intro s x
    rw [eg,eh]
    exact (((c.spaceV s).fderiv_right (m:=1) (by norm_num)).differentiable one_ne_zero x).hasFDerivAt

end
end EAS.Mild
#print axioms EAS.Mild.EulerPath.interval_fields

