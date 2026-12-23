import EASD.ViscousClosedRate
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

attribute [local instance] stateNormed
local instance (n k : ℕ) (T : ℝ) : NormedSpace ℝ (Path (StateSpace n k) T) :=
  @pathNormed (StateSpace n k) _ (stateNormed n k) T
variable {T ε : ℝ} (hT : 0 ≤ T) [NeZero n] (hk : (n : ℝ) < 2 * k)
variable {σ δ : ℝ} (hs : 0 < σ) (hd : σ < n) (hε : 0 < ε)
    (μ : Mollifier n) (hδ : 0 < δ)
    {u : Path (StateSpace n (k+1)) T} {v : Path (StateSpace n (k+1)) T}

omit [NeZero n] in
theorem projected_lipschitz {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (P : X →L[ℝ] Y) (f g : Path X T)
    (hd : ∀ t ∈ Icc (0:ℝ) T, HasDerivWithinAt ((fun z => f (projIcc 0 T hT z))) ((fun z => g (projIcc 0 T hT z)) t) (Icc 0 T) t)
    {C : ℝ} (hb : ∀ s, ‖P (g s)‖ ≤ C) (s r : Icc (0:ℝ) T) :
    ‖P (f s) - P (f r)‖ ≤ C * ‖s.val - r.val‖ := by
  have ha (t) (ht : t ∈ Icc (0:ℝ) T) :
      HasDerivWithinAt (fun x => P ((fun z => f (projIcc 0 T hT z)) x)) (P ((fun z => g (projIcc 0 T hT z)) t)) (Icc 0 T) t :=
    P.hasFDerivAt.comp_hasDerivWithinAt t (hd t ht)
  have hc := (convex_Icc (0:ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le ha
    (fun t _ => hb (projIcc 0 T hT t)) r.property s.property
  simpa only [projIcc_val] using hc

def lowVelocity (n k : ℕ) : StateSpace n (k+1) →L[ℝ] Lp (Pt n) ∞ (volume : Measure (Pt n)) :=
  baseMap.comp (ContinuousLinearMap.snd ℝ _ _)

end
end EAS.Mild
#print axioms EAS.Mild.projected_lipschitz
#print axioms EAS.Mild.lowVelocity

