import EASD.JoinRate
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

variable {s : ℝ} {F G H : Type*}

def stitch (s T : ℝ) (f g : ℝ → Pt n → F) :=
  joinTime T f (fun r => g (r-s))

theorem stitch_cont [TopologicalSpace F] {f g : ℝ → Pt n → F}
    (hs : s < T) (he : ∀ r ∈ Icc s T, f r = g (r-s))
    (hf : Continuous f.uncurry) (hg : Continuous g.uncurry) :
    Continuous (stitch s T f g).uncurry :=
  join_cont hs he hf (hg.comp ((continuous_fst.sub continuous_const).prodMk continuous_snd))

theorem stitch_map (s T : ℝ) (P : (Pt n → F) → (Pt n → G) → (Pt n → H))
    (f g : ℝ → Pt n → F) (u v : ℝ → Pt n → G) :
    (fun z => P (stitch s T f g z) (stitch s T u v z)) =
    stitch s T (fun z => P (f z) (u z)) (fun z => P (g z) (v z)) := by
  funext z
  unfold stitch joinTime
  split <;> rfl

theorem stitch_equation [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S : ℝ} {f g D E : ℝ → Pt n → F}
    (hs : s < T) (he : ∀ r ∈ Icc s T, f r = g (r-s))
    (hr : ∀ r ∈ Icc s T, D r = E (r-s))
    (hf : ∀ z ∈ Icc (0:ℝ) T, ∀ x, HasDerivWithinAt (fun r => f r x) (D z x) (Icc 0 T) z)
    (hg : ∀ z ∈ Icc (0:ℝ) S, ∀ x, HasDerivWithinAt (fun r => g r x) (E z x) (Icc 0 S) z)
    (z : ℝ) (hz : z ∈ Icc (0:ℝ) (s+S)) (x : Pt n) :
    HasDerivWithinAt (fun r => stitch s T f g r x) (stitch s T D E z x) (Icc 0 (s+S)) z := by
  rcases lt_or_ge z T with h|h
  · have eq : stitch s T D E z = D z := (join_left h).eq_of_nhds
    rw [eq]
    exact join_rate_left h (hf z ⟨hz.1,h.le⟩ x)
  · have ht := hs.trans_le h
    have eq : stitch s T D E z = E (z-s) := (join_right hr ht).eq_of_nhds
    rw [eq]
    exact join_rate_right ht he (hg _ ⟨sub_nonneg.mpr ht.le,sub_le_iff_le_add'.mpr hz.2⟩ x)

end
end EAS.Mild
#print axioms EAS.Mild.stitch_cont
#print axioms EAS.Mild.stitch_map
#print axioms EAS.Mild.stitch_equation

