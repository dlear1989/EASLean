import EASD.RestartPath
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

variable {F : Type*} {a s : ℝ} {f g : ℝ → Pt n → F}

def joinTime (a : ℝ) (f g : ℝ → Pt n → F) (t : ℝ) :=
  if t ≤ a then f t else g t

theorem join_left (ht : t < a) :
    joinTime a f g =ᶠ[𝓝 t] f := by
  filter_upwards [gt_mem_nhds ht] with r hr
  exact ite_eq_left (le_of_lt hr)

theorem join_right (he : ∀ r ∈ Icc s a, f r = g r) (ht : s < t) :
    joinTime a f g =ᶠ[𝓝 t] g := by
  filter_upwards [lt_mem_nhds ht] with r hr
  unfold joinTime
  split
  · exact he r ⟨le_of_lt hr,by assumption⟩
  · rfl

theorem join_cont [TopologicalSpace F] (hs : s < a) (he : ∀ r ∈ Icc s a, f r = g r)
    (hf : Continuous f.uncurry) (hg : Continuous g.uncurry) :
    Continuous (joinTime a f g).uncurry := by
  rw [continuous_iff_continuousAt]
  intro p
  rcases lt_or_ge p.1 a with h|h
  · apply (hf.continuousAt (x:=p)).congr
    filter_upwards [(join_left (f:=f) (g:=g) h).comp_tendsto (continuous_fst.tendsto p)] with z hz
    exact congrFun hz.symm _
  · apply (hg.continuousAt (x:=p)).congr
    filter_upwards [(join_right he (hs.trans_le h)).comp_tendsto
      (continuous_fst.tendsto p)] with z hz
    exact congrFun hz.symm _

end
end EAS.Mild
#print axioms EAS.Mild.join_left
#print axioms EAS.Mild.join_right
#print axioms EAS.Mild.join_cont

