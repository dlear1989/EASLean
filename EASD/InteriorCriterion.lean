import EASD.InteriorExtend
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
variable (c : InteriorPath σ Z T)

def EulerPath.toInterior (b : EulerPath σ Z T) : InteriorPath σ Z T where
  positive := b.positive
  W := b.W
  rho := b.rho
  vel := b.vel
  initial := b.initial
  density := b.density
  velocity := b.velocity
  spaceR s _ := b.spaceR s
  spaceV s _ := b.spaceV s
  equations := by
    constructor
    · intro s j x
      exact (b.equations.density s (Ioo_subset_Icc_self j) x).hasDerivAt (Icc_mem_nhds j.1 j.2)
    · intro s j x
      exact (b.equations.velocity s (Ioo_subset_Icc_self j) x).hasDerivAt (Icc_mem_nhds j.1 j.2)

include hk hs hd
theorem lifetimes_interior :
    lifetimes σ Z = {s | Nonempty (InteriorPath σ Z s)} := by
  ext s
  constructor
  · rintro ⟨b⟩
    exact ⟨b.toInterior⟩
  · rintro ⟨a⟩
    obtain ⟨b,_⟩ := a.extend hk hs hd
    exact ⟨b⟩

theorem InteriorPath.unique (b : InteriorPath σ Z S)
    (j : t ∈ Icc (0:ℝ) T) (i : t ∈ Icc (0:ℝ) S) :
    c.W ⟨t,j⟩ = b.W ⟨t,i⟩ ∧ c.rho t = b.rho t ∧ c.vel t = b.vel t := by
  obtain ⟨_,h,r,v⟩ := c.agrees hk hs hd j
  obtain ⟨_,g,s,u⟩ := b.agrees hk hs hd i
  exact ⟨h.symm.trans g,r.symm.trans s,v.symm.trans u⟩

theorem interior_criterion (hp : NonnegativeData Z)
    (hL : IsLUB {s | Nonempty (InteriorPath σ Z s)} L) :
    (∫⁻ s in Ico (0:ℝ) L, eLpNorm (fderiv ℝ (lifeVel σ Z s)) ∞ volume) = ⊤ := by
  rw [← lifetimes_interior hk hs hd] at hL
  exact maximal_continuation hk hs hd hp hL

end
end EAS.Mild
#print axioms EAS.Mild.lifetimes_interior
#print axioms EAS.Mild.InteriorPath.unique
#print axioms EAS.Mild.interior_criterion

