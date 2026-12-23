import EASD.MildScalarHeat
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

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]


theorem integral_of_scalar_deriv {f g : ℝ → X} (hf : Continuous f) (hg : Continuous g)
    (hd : ∀ L : X →L[ℝ] ℝ, ∀ t : ℝ, 0 < t → HasDerivAt (fun s => L (f s)) (L (g t)) t)
    (ht : 0 ≤ t) : f t = f 0 + ∫ s in (0:ℝ)..t, g s := by
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).mpr
  intro L
  rw [map_add,← L.intervalIntegral_comp_comm (hg.intervalIntegrable _ _)]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
    (L.continuous.comp hf).continuousOn (fun s hs => hd L s hs.1)
    ((L.continuous.comp hg).intervalIntegrable _ _)]
  simp

theorem derivative_of_integrated {f g : ℝ → X} (hg : Continuous g)
    (he : ∀ t, 0 ≤ t → f t = f 0 + ∫ s in (0:ℝ)..t, g s)
    (ht : 0 < t) : HasDerivAt f (g t) t := by
  have hh := intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 t)
    (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt
  apply (hh.const_add (f 0)).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds ht] with r hr
  exact he r (le_of_lt hr)

theorem orbit_heat_integral (A : ℝ → X →L[ℝ] X) (hA : ∀ z, Continuous fun s => A s z)
    (h0 : ∀ z, A 0 z = z) (f : Pt n → X) {M : ℝ} (hb : ∀ a, ‖f a‖ ≤ M)
    (he : ∀ s, 0 < s → ∀ a, gaussianFlow s f a = A s (f a))
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (ht : 0 ≤ t) :
    A t (f 0) = f 0 + ∫ s in (0:ℝ)..t, A s (PDE.laplacian f 0) := by
  have hh := integral_of_scalar_deriv (hA (f 0)) (hA (PDE.laplacian f 0))
    (fun L _ hs => scalar_orbit_heat A f hf.continuous hb he hf L hs) ht
  rwa [h0] at hh

end
end EAS.Mild
#print axioms EAS.Mild.integral_of_scalar_deriv
#print axioms EAS.Mild.derivative_of_integrated
#print axioms EAS.Mild.orbit_heat_integral