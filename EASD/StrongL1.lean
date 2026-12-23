import PDE.Spaces.Sobolev.Calculus.DifferenceQuotient.WeakDerivative
import EASD.StrongVelocityTime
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



open SobolevSpace.GraphSpace.DifferenceQuotient

theorem mass_cont_by_norm {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    (u : X → Mass n) (f : X → Pt n → ℝ)
    (hr : ∀ t, ⇑(u t) =ᵐ[volume] f t) (hc : ∀ x, Continuous fun t => f t x)
    (hn : Continuous fun t => ‖u t‖) : Continuous u := by
  have hi (t) := density_L1_representative _ _ (hr t)
  apply continuous_iff_continuousAt.mpr
  intro s
  let G := fun t x => |f t x| - |f t x - f s x|
  have hg (t) : Integrable (G t) :=
    (hi t).1.abs.sub (((hi t).1.sub (hi s).1).abs)
  have he (t) : ∫ x, G t x = ‖u t‖ - ‖u t - u s‖ := by
    have hh : ⇑(u t - u s) =ᵐ[volume] fun x => f t x - f s x :=
      (Lp.coeFn_sub _ _).trans ((hr t).sub (hr s))
    unfold G
    have hj : Integrable (fun x => |f t x - f s x|) := ((hi t).1.sub (hi s).1).abs
    rw [integral_sub (hi t).1.abs hj,
      (hi t).2,(density_L1_representative _ _ hh).2]
  have hl : Tendsto (fun t => ∫ x, G t x) (𝓝 s) (𝓝 (∫ x, G s x)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun x => |f s x|)
      (Eventually.of_forall fun t => (hg t).aestronglyMeasurable) _ (hi s).1.abs
    · exact Eventually.of_forall fun x =>
        ((hc x).abs.sub ((hc x).sub continuous_const).abs).tendsto s
    · refine Eventually.of_forall fun t => Eventually.of_forall fun x => ?_
      simpa only [G,Real.norm_eq_abs,sub_sub_cancel] using
        abs_norm_sub_norm_le (f t x) (f t x - f s x)
  have hz := (hn.tendsto s).sub hl
  simp only [he,sub_sub_cancel,sub_self,norm_zero] at hz
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hz

end
end EAS.Mild
#print axioms EAS.Mild.mass_cont_by_norm

