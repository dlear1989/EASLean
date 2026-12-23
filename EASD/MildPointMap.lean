import EASD.MildShiftSmooth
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

variable {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem point_map (P : X →L[ℝ] HeatLp n ∞ F)
    (h : ∀ z, ∃ f : Pt n → F, Continuous f ∧ ⇑(P z) =ᵐ[volume] f) :
    ∃ L : X →L[ℝ] F, ∀ z (f : Pt n → F), Continuous f → ⇑(P z) =ᵐ[volume] f → L z = f 0 := by
  choose b hc he using h
  have ha (z : X) (f : Pt n → F) (hf : Continuous f) (hh : ⇑(P z) =ᵐ[volume] f) :
      b z 0 = f 0 := congrFun (Measure.eq_of_ae_eq ((he z).symm.trans hh) (hc z) hf) _
  let M : X →ₗ[ℝ] F :=
    { toFun := fun z => b z 0
      map_add' := by
        intro z w
        apply ha (z+w) (b z + b w) ((hc z).add (hc w))
        rw [map_add]
        exact (Lp.coeFn_add _ _).trans ((he z).add (he w))
      map_smul' := by
        intro c z
        apply ha (c • z) (c • b z) (continuous_const.smul (hc z))
        rw [map_smul]
        filter_upwards [Lp.coeFn_smul c (P z),he z] with x hx hy
        exact hx.trans (congrArg (fun r : F => c • r) hy) }
  exact ⟨M.mkContinuous ‖P‖ (fun z =>
    (continuous_class_bound _ (hc z) (he z) 0).trans (P.le_opNorm z)),ha⟩

omit [CompleteSpace F] in
theorem point_orbit {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (P : X →L[ℝ] HeatLp n p F)
    (L : X →L[ℝ] F) (hL : ∀ z (f : Pt n → F), Continuous f → ⇑(P z) =ᵐ[volume] f → L z = f 0)
    (f : Pt n → X) (u : HeatLp n p F)
    (he : ∀ a, P (f a) = shiftLp p a u)
    (hr : ∃ b : Pt n → F, Continuous b ∧ ⇑u =ᵐ[volume] b) :
    ⇑u =ᵐ[volume] fun a => L (f a) := by
  obtain ⟨b,hb,h⟩ := hr
  apply h.trans
  apply EventuallyEq.of_eq
  funext a
  have hh : ⇑(P (f a)) =ᵐ[volume] translate a b := by
    rw [he]
    exact (shift_ae a u).trans (translate_ae a h)
  simpa only [translate,zero_add] using
    (hL (f a) (translate a b) (hb.comp (continuous_id.add continuous_const)) hh).symm

end
end EAS.Mild
#print axioms EAS.Mild.point_map
#print axioms EAS.Mild.point_orbit