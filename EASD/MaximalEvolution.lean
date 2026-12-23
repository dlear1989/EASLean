import EASD.MaximalGradient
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

omit [NeZero n] in
theorem live_nhds (j : t ∈ Ico (0:ℝ) T) :
    Icc (0:ℝ) T ∈ 𝓝[live σ Z] t := by
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds j.2)]
    with r hr h
  obtain ⟨_,_,a⟩ := hr
  exact ⟨a.1,le_of_lt h⟩

include hk hs hd
theorem maximal_strong (hp : NonnegativeData Z) :
    ContinuousOn (lifeState σ Z) (live σ Z) ∧ lifeState σ Z 0 = Z := by
  constructor
  · intro s j
    obtain ⟨U,c,a⟩ := live_cover hk hs hd hp j
    exact (lifeState_cont hk hs hd c s ⟨a.1,a.2.le⟩).mono_of_mem_nhdsWithin (live_nhds a)
  · obtain ⟨U,⟨c⟩⟩ := lifetimes_nonempty hk hs hd hp
    exact (lifeState_eq hk hs hd c (left_mem_Icc.mpr c.positive.le)).trans c.initial

theorem maximal_equations (hp : NonnegativeData Z) (j : t ∈ live σ Z) (x : Pt n) :
    HasDerivWithinAt (fun s => lifeRho σ Z s x)
      (rhoRate (lifeRho σ Z) (lifeVel σ Z) t x) (live σ Z) t ∧
    HasDerivWithinAt (fun s => lifeVel σ Z s x)
      (velRate σ (lifeRho σ Z) (lifeVel σ Z) t x) (live σ Z) t := by
  obtain ⟨U,c,a⟩ := live_cover hk hs hd hp j
  have ha : t ∈ Icc (0:ℝ) U := ⟨a.1,a.2.le⟩
  have h := life_fields_eq hk hs hd c ha
  have H := live_nhds (σ:=σ) (Z:=Z) a
  unfold rhoRate velRate
  rw [h.1,h.2]
  constructor
  · apply ((c.equations.density t ha x).mono_of_mem_nhdsWithin H).congr_of_eventuallyEq_of_mem _ j
    filter_upwards [H] with s i
    exact congrFun (life_fields_eq hk hs hd c i).1 x
  · apply ((c.equations.velocity t ha x).mono_of_mem_nhdsWithin H).congr_of_eventuallyEq_of_mem _ j
    filter_upwards [H] with s i
    exact congrFun (life_fields_eq hk hs hd c i).2 x

end
end EAS.Mild
#print axioms EAS.Mild.live_nhds
#print axioms EAS.Mild.maximal_strong
#print axioms EAS.Mild.maximal_equations

