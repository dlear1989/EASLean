import EASD.MildPointMap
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

variable [NeZero n] (hk : (n : ℝ) < 2 * k)
omit [NeZero n] in
include hk in
theorem density_continuous_rep (Z : StateSpace n k) :
    ∃ b : Pt n → ℝ, Continuous b ∧ ⇑(massClass Z.1) =ᵐ[volume] b := by
  obtain ⟨ρ,hρ,hr⟩ := EAS.FrequencyDecomposition.sobolev_uniform_representative hk
    (toRepresentative (densityHGraphCLM Z.1))
  exact ⟨ρ,hρ.continuous,(mass_base _).trans hr⟩

include hk in
theorem velocity_continuous_rep (Z : StateSpace n k) :
    ∃ b : Pt n → Pt n, Continuous b ∧ ⇑Z.2.val.1 =ᵐ[volume] b := by
  obtain ⟨u,hc,_,he⟩ := velocity_regular_representative (r := 1) (velocityExponent hk) Z.2
  exact ⟨u,hc.continuous,he⟩

def densityProjection (hk : (n : ℝ) < 2 * k) :
    StateSpace n k →L[ℝ] HeatLp n ∞ ℝ :=
  ((sobolevBoundedBaseCLM hk).comp densityHGraphCLM).comp (ContinuousLinearMap.fst ℝ _ _)

theorem densityProjection_ae (Z : StateSpace n k) :
    ⇑(densityProjection hk Z) =ᵐ[volume] massClass Z.1 :=
  (sobolevBoundedBaseCLM_ae hk _).trans (mass_base Z.1).symm


omit [NeZero n] in
theorem orbit_eval {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (P : X →L[ℝ] HeatLp n p F) (Q : X →L[ℝ] HeatLp n ∞ F)
    (f : X → Pt n → X) (hq : ∀ z, ⇑(Q z) =ᵐ[volume] P z)
    (hr : ∀ z, ∃ b : Pt n → F, Continuous b ∧ ⇑(P z) =ᵐ[volume] b)
    (hs : ∀ z a, P (f z a) = shiftLp p a (P z)) :
    ∃ L : X →L[ℝ] F, ∀ z, ⇑(P z) =ᵐ[volume] fun a => L (f z a) := by
  obtain ⟨L,hL⟩ := point_map Q (fun z => (hr z).imp fun _ h => ⟨h.1,(hq z).trans h.2⟩)
  exact ⟨L,fun z => point_orbit P L (fun x b hc he => hL x b hc ((hq x).trans he))
    (f z) (P z) (hs z) (hr z)⟩

include hk in
theorem density_point :
    ∃ L : StateSpace n k →L[ℝ] ℝ, ∀ Z : StateSpace n k,
      ⇑(massClass Z.1) =ᵐ[volume] fun a => L (shiftState Z a) :=
  @orbit_eval n (StateSpace n k) ℝ _ (stateNormed n k) _ _ _ 1 _
    ((ContinuousLinearMap.fst ℝ _ _).comp (observe n k)) (densityProjection hk)
    shiftState (densityProjection_ae hk) (density_continuous_rep hk) (fun z a => shiftMass a z.1)

include hk in
theorem velocity_point :
    ∃ L : StateSpace n k →L[ℝ] Pt n, ∀ Z : StateSpace n k,
      ⇑Z.2.val.1 =ᵐ[volume] fun a => L (shiftState Z a) :=
  @orbit_eval n (StateSpace n k) (Pt n) _ (stateNormed n k) _ _ _ ∞ _
    ((ContinuousLinearMap.snd ℝ _ _).comp (observe n k))
    ((ContinuousLinearMap.snd ℝ _ _).comp (observe n k))
    shiftState (fun _ => EventuallyEq.rfl) (velocity_continuous_rep hk) (fun _ _ => rfl)

end
end EAS.Mild
#print axioms EAS.Mild.density_continuous_rep
#print axioms EAS.Mild.velocity_continuous_rep
#print axioms EAS.Mild.densityProjection
#print axioms EAS.Mild.densityProjection_ae
#print axioms EAS.Mild.orbit_eval
#print axioms EAS.Mild.density_point
#print axioms EAS.Mild.velocity_point