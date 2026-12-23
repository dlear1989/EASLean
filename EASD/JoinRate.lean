import EASD.RestartJoin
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

variable {S s : ℝ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f g : ℝ → Pt n → F} {D : F}

theorem local_rate {I J : Set ℝ} {x : Pt n}
    (hd : HasDerivWithinAt (fun z => f z x) D I t)
    (hi : I ∈ 𝓝[J] t) (he : g =ᶠ[𝓝 t] f) :
    HasDerivWithinAt (fun z => g z x) D J t := by
  apply (hd.mono_of_mem_nhdsWithin hi).congr_of_eventuallyEq _ (congrFun he.eq_of_nhds x)
  filter_upwards [he.filter_mono nhdsWithin_le_nhds] with z hz
  exact congrFun hz x

theorem join_rate_left {x : Pt n} (ht : t < T)
    (hd : HasDerivWithinAt (fun z => f z x) D (Icc 0 T) t) :
    HasDerivWithinAt (fun z => joinTime T f g z x) D (Icc 0 S) t := by
  apply local_rate hd _ (join_left ht)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht)]
    with z hz h
  exact ⟨hz.1,le_of_lt h⟩

theorem join_rate_right {x : Pt n} (ht : s < t)
    (he : ∀ r ∈ Icc s T, f r = g (r-s))
    (hd : HasDerivWithinAt (fun z => g z x) D (Icc 0 S) (t-s)) :
    HasDerivWithinAt (fun z => joinTime T f (fun r => g (r-s)) z x) D (Icc 0 (s+S)) t := by
  have hm : MapsTo (fun z => z-s) (Icc s (s+S)) (Icc 0 S) := by
    intro z h
    exact ⟨sub_nonneg.mpr h.1,sub_le_iff_le_add'.mpr h.2⟩
  have ha : HasDerivWithinAt (fun z => z-s) 1 (Icc s (s+S)) t :=
    ((hasDerivAt_id' t).sub_const s).hasDerivWithinAt
  have hb := hd.scomp t ha hm
  rw [one_smul] at hb
  apply local_rate (f:=fun r => g (r-s)) hb _ (join_right he ht)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds ht)]
    with z hz h
  exact ⟨le_of_lt h,hz.2⟩

end
end EAS.Mild
#print axioms EAS.Mild.local_rate
#print axioms EAS.Mild.join_rate_left
#print axioms EAS.Mild.join_rate_right

