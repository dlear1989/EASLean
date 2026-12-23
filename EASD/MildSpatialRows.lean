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
variable {T ε σ : ℝ} (hT : 0 ≤ T) [NeZero n] (hk : (n : ℝ) < 2 * k) (hk0 : 0 < k)
    (hs : 0 < σ) (hd : σ < n) (hε : 0 < ε)
    (μ : Mollifier n) {δ : ℝ} (hδ : 0 < δ)



variable {u : Path (StateSpace n k) T}


variable (hu : ContDiff ℝ (⊤ : ℕ∞) (shiftPath u)) (q : Spatial u)
include hk hu in
theorem density_derivative (s : Icc (0:ℝ) T) (α : List (Fin n)) :
    ⇑(massClass (derivativePath u α s).1) =ᵐ[volume]
      iteratedPartialDeriv α (fun x => q.R x s) := by
  obtain ⟨L,hL⟩ := density_point hk
  exact derivative_observed L (fun Z => massClass Z.1) hL hu s
    (eval_spatial q.smoothR s).continuous (q.repR s) α

include hk hu in
theorem velocity_derivative (s : Icc (0:ℝ) T) (α : List (Fin n)) :
    ⇑(derivativePath u α s).2.val.1 =ᵐ[volume]
      iteratedPartialDeriv α (fun x => q.V x s) := by
  obtain ⟨L,hL⟩ := velocity_point hk
  exact derivative_observed L (fun Z => Z.2.val.1) hL hu s
    (eval_spatial q.smoothV s).continuous (q.repV s) α

include hk hu in
theorem density_L2_row (s : Icc (0:ℝ) T) (α : List (Fin n)) :
    ⇑((derivativePath u α s).1.val.1.val (baseIndex n k)) =ᵐ[volume]
      iteratedPartialDeriv α (fun x => q.R x s) :=
  (mass_base _).symm.trans (density_derivative hk hu q s α)

include hk hu in
theorem velocity_L2_row (s : Icc (0:ℝ) T) (α : List (Fin n)) (i : Fin (k+1) → Fin n) :
    ⇑((derivativePath u α s).2.val.2 i) =ᵐ[volume]
      iteratedPartialDeriv (List.ofFn i ++ α) (fun x => q.V x s) := by
  have hw := (mem_graph_iff_weak (derivativePath u α s).2.val).mp
    (derivativePath u α s).2.property i
  have he := velocity_derivative hk hu q s α
  have hh := hw.congr_ae (by simpa only [domainMeasure,TopologicalSpace.Opens.coe_top,
    Measure.restrict_univ] using he) EventuallyEq.rfl
  have hc := VectorValued.hasWeakDerivativeOn_iteratedPartialDeriv (Ω := ⊤)
    (contDiff_top_iteratedPartialDeriv (eval_spatial q.smoothV s) α) (List.ofFn i)
  rw [funext (iteratedPartialDeriv_append (List.ofFn i) α _)]
  simpa only [domainMeasure,TopologicalSpace.Opens.coe_top,Measure.restrict_univ] using hh.ae_eq hc

end
end EAS.Mild
#print axioms EAS.Mild.density_derivative
#print axioms EAS.Mild.velocity_derivative
#print axioms EAS.Mild.density_L2_row
#print axioms EAS.Mild.velocity_L2_row