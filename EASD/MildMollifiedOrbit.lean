import EASD.MildObserveExt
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

variable {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {p : ℝ≥0∞} [Fact (1 ≤ p)]
variable (μ : Mollifier n) {δ : ℝ} (hδ : 0 < δ)
include hδ in
theorem convolution_projection (P : X →L[ℝ] HeatLp n p F) {f : Pt n → X} (hf : Continuous f)
    {u v : HeatLp n p F} (he : ∀ a, P (f a) = shiftLp p a u)
    (hv : ⇑v =ᵐ[volume] mollifyVector μ δ u) (a : Pt n) :
    P ((scaled μ δ ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] f) a) = shiftLp p a v := by
  have hc : TranslationContinuous u := (P.continuous.comp hf).congr (fun b => he b)
  have hi : Integrable (scaled μ δ) := (scaled_contDiff μ (ε := δ)).continuous.integrable_of_hasCompactSupport
    (scaled_hasCompactSupport μ hδ)
  have hs : Integrable (fun y => scaled μ δ y • f (a-y)) :=
    (scaled_hasCompactSupport μ hδ).convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
      (scaled_contDiff μ).continuous hf.locallyIntegrable a
  change P (∫ y, scaled μ δ y • f (a-y)) = _
  rw [← P.integral_comp_comm hs,← average_mollifier μ hδ hc hv,← shift_average hi hc]
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by simp only [map_smul,he]


include hδ in
theorem smooth_projection_pair (P : X →L[ℝ] Mass n) (Q : X →L[ℝ] HeatLp n ∞ (Pt n))
    (inj : ∀ x y, P x = P y → Q x = Q y → x = y)
    (f g : Pt n → X) (hf : Continuous f) (z w : X)
    (hf1 : ∀ a, P (f a) = shiftLp 1 a (P z)) (hf2 : ∀ a, Q (f a) = shiftLp ∞ a (Q z))
    (hg1 : ∀ a, P (g a) = shiftLp 1 a (P w)) (hg2 : ∀ a, Q (g a) = shiftLp ∞ a (Q w))
    (hp : ⇑(P w) =ᵐ[volume] mollifyVector μ δ (P z))
    (hq : ⇑(Q w) =ᵐ[volume] mollifyVector μ δ (Q z)) :
    ContDiff ℝ (⊤ : ℕ∞) g := by
  have he : g = (scaled μ δ ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] f) := by
    funext a
    exact inj _ _ ((hg1 a).trans (convolution_projection μ hδ P hf hf1 hp a).symm)
      ((hg2 a).trans (convolution_projection μ hδ Q hf hf2 hq a).symm)
  rw [he]
  exact (scaled_hasCompactSupport μ hδ).contDiff_convolution_left _
    (scaled_contDiff μ) hf.locallyIntegrable

attribute [local instance] stateNormed
variable [NeZero n] (hk : (n : ℝ) < 2 * k)
include hk in
theorem mollified_orbit_smooth (Z : StateSpace n k) :
    ContDiff ℝ (⊤ : ℕ∞) (shiftState (mollifyState μ hδ Z)) :=
  @smooth_projection_pair n (StateSpace n k) _ (stateNormed n k) (state_complete n k) μ δ hδ
    ((ContinuousLinearMap.fst ℝ _ _).comp (observe n k))
    ((ContinuousLinearMap.snd ℝ _ _).comp (observe n k))
    (fun _ _ h1 h2 => observe_injective n k (Prod.ext h1 h2))
    (shiftState Z) (shiftState (mollifyState μ hδ Z)) (shiftState_continuous hk Z)
    Z (mollifyState μ hδ Z)
    (fun b => congrArg Prod.fst (observe_shift Z b))
    (fun b => congrArg Prod.snd (observe_shift Z b))
    (fun b => congrArg Prod.fst (observe_shift (mollifyState μ hδ Z) b))
    (fun b => congrArg Prod.snd (observe_shift (mollifyState μ hδ Z) b))
    (massClass_mollify μ hδ Z.1) (mollifyBase_ae μ hδ Z.2.val.1)

end
end EAS.Mild
#print axioms EAS.Mild.convolution_projection
#print axioms EAS.Mild.smooth_projection_pair
#print axioms EAS.Mild.mollified_orbit_smooth