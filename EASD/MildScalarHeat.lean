import EASD.MildFreeOperator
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

omit [CompleteSpace X] in
theorem map_laplacian (P : X →L[ℝ] ℝ) {f : Pt n → X} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (x : Pt n) : PDE.laplacian (P ∘ f) x = P (PDE.laplacian f x) := by
  unfold PDE.laplacian
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => congrFun (map_partials P hf [i,i]) x

theorem scalar_orbit_heat (A : ℝ → X →L[ℝ] X) (f : Pt n → X) (hc : Continuous f)
    {M : ℝ} (hb : ∀ a, ‖f a‖ ≤ M)
    (he : ∀ s, 0 < s → ∀ a, gaussianFlow s f a = A s (f a))
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (L : X →L[ℝ] ℝ) (ht : 0 < t) :
    HasDerivAt (fun s => L (A s (f 0))) (L (A t (PDE.laplacian f 0))) t := by
  have hh (s : ℝ) (hs : 0 < s) : gaussianFlow s (L ∘ f) = (L.comp (A s)) ∘ f := by
    funext a
    rw [← heat_project_orbit hc hb hs a L,he s hs]
    rfl
  have ha : ∃ C, ∀ y, |(L ∘ f) y| ≤ C := by
    refine ⟨‖L‖*M,fun y => ?_⟩
    exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hb y) (norm_nonneg _))
  have hd := heat_trace_deriv (L ∘ f) (L.continuous.comp hc) ha 0 ht
  rw [hh t ht,map_laplacian _ hf] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds ht] with s hs
  exact (congrFun (hh s hs) 0).symm

end
end EAS.Mild
#print axioms EAS.Mild.map_laplacian
#print axioms EAS.Mild.scalar_orbit_heat