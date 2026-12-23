import EASD.LifeDensity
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

def lifeG (σ : ℝ) (Z : StateSpace n (k+1)) (t : ℝ) :=
  sSup {a : ℝ | ∃ T : ℝ, ∃ c : EulerPath σ Z T, t ∈ Icc (0:ℝ) T ∧ a = c.G t}

include hk hs hd
theorem lifeG_eq (c : EulerPath σ Z T) (j : t ∈ Icc (0:ℝ) T) :
    lifeG σ Z t = c.G t := by
  unfold lifeG
  have he : {a : ℝ | ∃ S : ℝ, ∃ b : EulerPath σ Z S, t ∈ Icc (0:ℝ) S ∧ a = b.G t} =
      {c.G t} := by
    ext a
    constructor
    · rintro ⟨S,b,i,rfl⟩
      have hw := EulerPath.same_time hk hs hd b c i j
      have hv : b.vel t = c.vel t := ((b.same_at c _ _).mp hw).2
      change b.G t = c.G t
      unfold EulerPath.G EulerPath.uJet
      rw [pin_eq b.positive.le i,pin_eq c.positive.le j,hv]
    · rintro (rfl : a = c.G t)
      exact ⟨T,c,j,rfl⟩
  rw [he,csSup_singleton]

theorem lifeG_on (c : EulerPath σ Z T) :
    ContinuousOn (lifeG σ Z) (Icc (0:ℝ) T) :=
  (c.jet_cont hk).1.continuousOn.congr fun _ j => lifeG_eq hk hs hd c j

theorem lifeG_interior (hL : IsLUB (lifetimes σ Z) L) :
    ContinuousOn (lifeG σ Z) (Ico (0:ℝ) L) := by
  intro t j
  obtain ⟨U,hu,⟨c⟩⟩ := below_lifetime hL j.2
  apply (lifeG_on hk hs hd c t ⟨j.1,hu.le⟩).mono_of_mem_nhdsWithin
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hu)]
    with r hr h
  exact ⟨hr.1,le_of_lt h⟩

end
end EAS.Mild
#print axioms EAS.Mild.lifeG_eq
#print axioms EAS.Mild.lifeG_on
#print axioms EAS.Mild.lifeG_interior

