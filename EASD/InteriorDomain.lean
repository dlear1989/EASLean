import EASD.InteriorCriterion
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

def InteriorPath.restrict (hS : 0 < S) (h : S ≤ T) : InteriorPath σ Z S where
  positive := hS
  W := c.W.comp ⟨fun s => ⟨s.val,s.property.1,s.property.2.trans h⟩,
    continuous_subtype_val.subtype_mk _⟩
  rho := c.rho
  vel := c.vel
  initial := c.initial
  density s := c.density ⟨s.val,s.property.1,s.property.2.trans h⟩
  velocity s := c.velocity ⟨s.val,s.property.1,s.property.2.trans h⟩
  spaceR s j := c.spaceR s ⟨j.1,j.2.trans h⟩
  spaceV s j := c.spaceV s ⟨j.1,j.2.trans h⟩
  equations := by
    constructor
    · exact fun s j => c.equations.density s ⟨j.1,j.2.trans_le h⟩
    · exact fun s j => c.equations.velocity s ⟨j.1,j.2.trans_le h⟩

include hk hs hd
theorem interior_domain (hp : NonnegativeData Z) (hL : IsLUB (lifetimes σ Z) L) :
    {s | Nonempty (InteriorPath σ Z s)} = Ioo 0 L := by
  ext s
  constructor
  · rintro ⟨a⟩
    have j := (a.agrees hk hs hd (right_mem_Icc.mpr a.positive.le)).1
    rw [live_eq hk hs hd hp hL] at j
    exact ⟨a.positive,j.2⟩
  · intro j
    obtain ⟨U,hu,⟨b⟩⟩ := below_lifetime hL j.2
    exact ⟨b.toInterior.restrict j.1 hu.le⟩

theorem interior_global_domain (h : live σ Z = Ici 0) (hp : NonnegativeData Z) :
    {s | Nonempty (InteriorPath σ Z s)} = Ioi 0 := by
  ext s
  constructor
  · rintro ⟨a⟩
    exact a.positive
  · intro j
    have hj : s ∈ live σ Z := by rw [h]; exact (show 0 < s from j).le
    obtain ⟨U,b,u⟩ := live_cover hk hs hd hp hj
    exact ⟨b.toInterior.restrict j u.2.le⟩

end
end EAS.Mild
#print axioms EAS.Mild.interior_domain
#print axioms EAS.Mild.interior_global_domain

