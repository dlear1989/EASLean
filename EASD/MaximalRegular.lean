import EASD.MaximalEvolution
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
theorem maximal_joint (hp : NonnegativeData Z) :
    ContinuousOn (lifeRho σ Z).uncurry (live σ Z ×ˢ univ) ∧
    ContinuousOn (lifeVel σ Z).uncurry (live σ Z ×ˢ univ) := by
  have H (p : ℝ × Pt n) (j : p ∈ live σ Z ×ˢ univ) :
      ∃ U, ∃ _ : EulerPath σ Z U,
        ∀ᶠ q in 𝓝[live σ Z ×ˢ (univ : Set (Pt n))] p, q.1 ∈ Icc (0:ℝ) U := by
    obtain ⟨U,c,a⟩ := live_cover hk hs hd hp j.1
    refine ⟨U,c,?_⟩
    have h : ∀ᶠ q : ℝ × Pt n in 𝓝 p, q.1 < U :=
      (continuous_fst.tendsto p).eventually (gt_mem_nhds a.2)
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds h] with q hq h'
    obtain ⟨_,_,i⟩ := hq.1
    exact ⟨i.1,le_of_lt h'⟩
  constructor
  · intro p j
    obtain ⟨U,c,a⟩ := H p j
    apply c.rc.continuousWithinAt.congr_of_eventuallyEq_of_mem _ j
    filter_upwards [a] with q h
    exact congrFun (life_fields_eq hk hs hd c h).1 _
  · intro p j
    obtain ⟨U,c,a⟩ := H p j
    apply c.uc.continuousWithinAt.congr_of_eventuallyEq_of_mem _ j
    filter_upwards [a] with q h
    exact congrFun (life_fields_eq hk hs hd c h).2 _

theorem maximal_representatives (a : t ∈ live σ Z) :
    ⇑(massClass (lifeState σ Z t).1) =ᵐ[volume] lifeRho σ Z t ∧
    ⇑(lifeState σ Z t).2.val.1 =ᵐ[volume] lifeVel σ Z t ∧
    ContDiff ℝ 1 (lifeRho σ Z t) ∧ ContDiff ℝ 2 (lifeVel σ Z t) := by
  obtain ⟨U,⟨c⟩,j⟩ := a
  obtain ⟨h,g⟩ := life_fields_eq hk hs hd c j
  rw [h,g,lifeState_eq hk hs hd c j]
  exact ⟨c.density ⟨t,j⟩,c.velocity ⟨t,j⟩,c.spaceR t,c.spaceV t⟩

end
end EAS.Mild
#print axioms EAS.Mild.maximal_joint
#print axioms EAS.Mild.maximal_representatives

