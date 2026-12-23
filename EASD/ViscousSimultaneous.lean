import Mathlib.Data.Set.Finite.List
import EASD.ViscousVelocityJet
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
variable {T ε : ℝ} (hT : 0 ≤ T) 
variable {u : Path (StateSpace n k) T}
variable {Z W : StateSpace n k}

theorem simultaneous {X I : Type*} [TopologicalSpace X] [WeaklyLocallyCompactSpace X]
    [SigmaCompactSpace X] [Finite I] (f : I → ℕ → X → ℝ)
    (h : ∀ i, Equicontinuous (f i) ∧ ∃ C : ℝ, ∀ j x, ‖f i j x‖ ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : I → X → ℝ, ∀ i, Continuous (g i) ∧
      ∀ K : Set X, IsCompact K → TendstoUniformlyOn (f i ∘ φ) (g i) atTop K := by
  let := Fintype.ofFinite I
  let u := fun j x i => f i j x
  have he : Equicontinuous u := by
    intro x
    apply Metric.equicontinuousAt_iff_right.mpr
    intro e he
    have hh := eventually_all.mpr fun i => Metric.equicontinuousAt_iff_right.mp ((h i).1 x) e he
    filter_upwards [hh] with y hy j
    rw [dist_eq_norm]
    exact (pi_norm_lt_iff he).mpr fun i => (dist_eq_norm _ _).symm.trans_lt (hy i j)
  choose M hM using fun i => (h i).2
  obtain ⟨B,hB⟩ := Finite.bddAbove_range M
  have hb (j x) : ‖u j x‖ ≤ max 0 B := by
    apply (pi_norm_le_iff_of_nonneg (le_max_left 0 B)).mpr
    exact fun i => (hM i j x).trans ((hB (mem_range_self i)).trans (le_max_right _ _))
  obtain ⟨φ,hφ,g,hg⟩ := compact_extraction u he hb
  refine ⟨φ,hφ,fun i x => g x i,fun i => ⟨(continuous_apply i).comp g.continuous,?_⟩⟩
  intro K hK
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro e he
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hg K hK) e he] with j hj x hx
  rw [dist_eq_norm]
  exact (norm_le_pi_norm (g x - u (φ j) x) i).trans_lt (by rw [← dist_eq_norm]; exact hj x hx)

end
end EAS.Mild
#print axioms EAS.Mild.simultaneous

