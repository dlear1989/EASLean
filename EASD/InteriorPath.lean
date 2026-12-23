import EASD.GaussianState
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
structure InteriorPath (σ : ℝ) (Z : StateSpace n (k+1)) (T : ℝ) where
  positive : 0 < T
  W : Path (StateSpace n (k+1)) T
  rho : ℝ → Pt n → ℝ
  vel : ℝ → Pt n → Pt n
  initial : W ⟨0,left_mem_Icc.mpr positive.le⟩ = Z
  density : ∀ t : Icc (0:ℝ) T, ⇑(massClass (W t).1) =ᵐ[volume] rho t
  velocity : ∀ t : Icc (0:ℝ) T, ⇑(W t).2.val.1 =ᵐ[volume] vel t
  spaceR : ∀ t ∈ Icc (0:ℝ) T, ContDiff ℝ 1 (rho t)
  spaceV : ∀ t ∈ Icc (0:ℝ) T, ContDiff ℝ 2 (vel t)
  equations : EulerEquations σ T rho vel

variable (c : InteriorPath σ Z T)

def InteriorPath.R (s : ℝ) := c.rho (pin c.positive.le s)
def InteriorPath.V (s : ℝ) := c.vel (pin c.positive.le s)

omit [NeZero n] in
theorem InteriorPath.reps (s : Icc (0:ℝ) T) :
    ⇑(massClass (c.W s).1) =ᵐ[volume] c.R s ∧ ⇑(c.W s).2.val.1 =ᵐ[volume] c.V s := by
  unfold InteriorPath.R InteriorPath.V
  rw [pin_eq c.positive.le s.property]
  exact ⟨c.density s,c.velocity s⟩

omit [NeZero n] in
theorem InteriorPath.reg (s : ℝ) : ContDiff ℝ 1 (c.R s) ∧ ContDiff ℝ 2 (c.V s) :=
  ⟨c.spaceR _ (projIcc 0 T c.positive.le s).property,
    c.spaceV _ (projIcc 0 T c.positive.le s).property⟩

omit [NeZero n] in
theorem InteriorPath.interior : EulerEquations σ T c.R c.V := by
  constructor
  · intro s j x
    unfold InteriorPath.R InteriorPath.V
    rw [pin_eq c.positive.le (Ioo_subset_Icc_self j)]
    apply (c.equations.density s j x).congr_of_eventuallyEq
    filter_upwards [Icc_mem_nhds j.1 j.2] with z h
    rw [pin_eq c.positive.le h]
  · intro s j x
    unfold InteriorPath.R InteriorPath.V
    rw [pin_eq c.positive.le (Ioo_subset_Icc_self j)]
    apply (c.equations.velocity s j x).congr_of_eventuallyEq
    filter_upwards [Icc_mem_nhds j.1 j.2] with z h
    rw [pin_eq c.positive.le h]

end
end EAS.Mild
#print axioms EAS.Mild.InteriorPath.reps
#print axioms EAS.Mild.InteriorPath.reg
#print axioms EAS.Mild.InteriorPath.interior

