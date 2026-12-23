import EASD.CharacteristicChain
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

omit [NeZero n] in
theorem bounded_joint {E : Type*} [NormedAddCommGroup E] {F : ℝ → Pt n → E}
    (hT : 0 ≤ T) {b : Icc (0:ℝ) T → (Pt n →ᵇ E)} (hc : Continuous b)
    (he : ∀ s, ⇑(b s) = F s) :
    ContinuousOn F.uncurry (Icc (0:ℝ) T ×ˢ univ) := by
  let f := fun t => b (projIcc 0 T hT t)
  have hf : Continuous f := hc.comp continuous_projIcc
  have hh : Continuous (fun p : ℝ × Pt n => f p.1 p.2) :=
    continuous_eval.comp ((hf.comp continuous_fst).prodMk continuous_snd)
  apply hh.continuousOn.congr
  intro p j
  simp only [f, Function.uncurry,projIcc_of_mem hT j.1,he]

variable (c : EulerPath σ Z T)
include hk
theorem EulerPath.drho_joint :
    ContinuousOn (fun p : ℝ × Pt n => fderiv ℝ (c.rho p.1) p.2) (Icc (0:ℝ) T ×ˢ univ) := by
  obtain ⟨_,h,e⟩ := c.bounded_drho hk
  exact bounded_joint (F:=fun s => fderiv ℝ (c.rho s)) c.positive.le h e

theorem EulerPath.dvel_joint :
    ContinuousOn (fun p : ℝ × Pt n => fderiv ℝ (c.vel p.1) p.2) (Icc (0:ℝ) T ×ˢ univ) := by
  obtain ⟨_,h,e⟩ := c.bounded_dvel hk
  exact bounded_joint (F:=fun s => fderiv ℝ (c.vel s)) c.positive.le h e

end
end EAS.Mild
#print axioms EAS.Mild.bounded_joint
#print axioms EAS.Mild.EulerPath.drho_joint
#print axioms EAS.Mild.EulerPath.dvel_joint

