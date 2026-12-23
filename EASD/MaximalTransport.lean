import EASD.MaximalTrack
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
theorem maximal_flow_compact (b : EulerPath σ Z T) :
    (∀ x, Track b.vel T x (fun r => lifeFlow σ Z r x)) ∧
    ∀ t ∈ Icc (0:ℝ) T, Function.Surjective (lifeFlow σ Z t) := by
  obtain ⟨X,h0,_,hD,hO,_⟩ := b.transport_flow hk
  have he (x) (s) (a : s ∈ Icc (0:ℝ) T) : lifeFlow σ Z s x = X s x :=
    lifeFlow_eq hk hs hd b (f:=fun r => X r x) ⟨h0 x,hD x⟩ a
  constructor
  · intro x
    refine ⟨(he x 0 (left_mem_Icc.mpr b.positive.le)).trans (h0 x),fun s a => ?_⟩
    dsimp only
    rw [he x s a]
    exact (hD x s a).congr (fun _ i => he x _ i) (he x s a)
  · intro s a y
    obtain ⟨x,hx⟩ := hO s a y
    exact ⟨x,(he x s a).trans hx⟩

theorem maximal_flow_derivative (hp : NonnegativeData Z) (j : t ∈ live σ Z) (x : Pt n) :
    HasDerivWithinAt (fun s => lifeFlow σ Z s x)
      (lifeVel σ Z t (lifeFlow σ Z t x)) (live σ Z) t := by
  obtain ⟨U,b,a⟩ := live_cover hk hs hd hp j
  have i : t ∈ Icc (0:ℝ) U := ⟨a.1,a.2.le⟩
  rw [(life_fields_eq hk hs hd b i).2]
  exact (((maximal_flow_compact hk hs hd b).1 x).2 t i).mono_of_mem_nhdsWithin (live_nhds a)

theorem maximal_flow_displacement (hp : NonnegativeData Z) (j : t ∈ live σ Z) (x : Pt n) :
    ‖lifeFlow σ Z t x - x‖ ≤ t * ‖Z.2.val.1‖ := by
  obtain ⟨U,⟨b⟩,a⟩ := j
  obtain ⟨h0,h⟩ := (maximal_flow_compact hk hs hd b).1 x
  have hb := norm_image_sub_le_of_norm_deriv_le_segment' h
    (fun s i => (b.basic_bounds hk hs hd hp s ⟨i.1,i.2.le⟩).2 _) t a
  change lifeFlow σ Z 0 x = x at h0
  rwa [h0,sub_zero,mul_comm] at hb

end
end EAS.Mild
#print axioms EAS.Mild.maximal_flow_compact
#print axioms EAS.Mild.maximal_flow_derivative
#print axioms EAS.Mild.maximal_flow_displacement

