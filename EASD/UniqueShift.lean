import EASD.UniqueShort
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

variable {σ K ε : ℝ} {ρ r : ℝ → Pt n → ℝ} {u v : ℝ → Pt n → Pt n}

variable {S a : ℝ}

theorem shift_rate {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} {D : F} (h : HasDerivWithinAt f D (Icc 0 T) (a+t))
    (hm : MapsTo (fun z => a+z) (Icc 0 S) (Icc 0 T)) :
    HasDerivWithinAt (fun z => f (a+z)) D (Icc 0 S) t := by
  have he : HasDerivWithinAt (fun z => a+z) 1 (Icc 0 S) t :=
    ((hasDerivAt_id' t).const_add a).hasDerivWithinAt
  simpa only [one_smul,Function.comp_def] using h.scomp t he hm

theorem shift_cont {F : Type*} [TopologicalSpace F] {f : ℝ → Pt n → F}
    (h : Continuous f.uncurry) (a : ℝ) :
    Continuous (Function.uncurry (fun z => f (a+z))) :=
  h.comp ((continuous_const.add continuous_fst).prodMk continuous_snd)

theorem EulerRegular.shift (h : EulerRegular σ T K ρ u)
    (ha : 0 ≤ a) (hs : a+S ≤ T) :
    EulerRegular σ S K (fun t => ρ (a+t)) (fun t => u (a+t)) := by
  have hm : MapsTo (fun z => a+z) (Icc 0 S) (Icc 0 T) :=
    fun z j => ⟨add_nonneg ha j.1,(add_le_add_right j.2 a).trans hs⟩
  have he : ClosedEuler σ S (fun t => ρ (a+t)) (fun t => u (a+t)) := by
    constructor
    · exact fun t j x => shift_rate (h.eqn.density _ (hm j) x) hm
    · exact fun t j x => shift_rate (h.eqn.velocity _ (hm j) x) hm
  exact ⟨⟨he,shift_cont h.rc a,shift_cont h.uc a,
    fun _ j => h.rd _ (hm j),fun _ j => h.ud _ (hm j),fun _ j => h.pair _ (hm j),
    fun _ j => h.grad _ (hm j),fun _ j => h.gradMass _ (hm j),
    fun _ j => h.second _ (hm j)⟩,shift_cont h.rate a,
    fun _ j => h.cr _ (hm j),fun _ j => h.cu _ (hm j)⟩

end
end EAS.Mild
#print axioms EAS.Mild.shift_rate
#print axioms EAS.Mild.shift_cont
#print axioms EAS.Mild.EulerRegular.shift

