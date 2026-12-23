import EASD.MildFreeMap
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace EAS.Mild
noncomputable section
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
variable {T S a ε B : ℝ} (K : Kernel X ε B) (hT : 0 ≤ T) (hS : 0 ≤ S)
    (ha : 0 ≤ a) (he : a + S ≤ T)



theorem Kernel.smooth_data (A : X →L[ℝ] Path X T) {z : X} {u : Path X T}
    (hu : K.Solves hT (A z) u) :
    ∃ G : X → Path X T, G z = u ∧ ContDiffAt ℝ (⊤ : ℕ∞) G z ∧
      ∀ᶠ w in 𝓝 z, K.Solves hT (A w) (G w) := by
  obtain ⟨G,he,hg,hs⟩ := K.smooth_inverse hT hu
  exact ⟨G ∘ A,he,hg.comp z A.contDiff.contDiffAt,A.continuous.continuousAt.eventually hs⟩

abbrev pathNormed (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] (T : ℝ) :
    NormedSpace ℝ (Path X T) := inferInstance

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
theorem Kernel.data_family (A : X →L[ℝ] Path X T) {Z : Y → X} {u : Y → Path X T}
    {x : Y} (hz : ContDiffAt ℝ (⊤ : ℕ∞) Z x)
    (hu : ∀ᶠ y in 𝓝 x, K.Solves hT (A (Z y)) (u y)) :
    ContDiffAt ℝ (⊤ : ℕ∞) u x :=
  K.smooth_family hT (A.contDiff.contDiffAt.comp x hz) hu

open SobolevSpace.Approximation Filter
open PDE HeatEquation.WholeSpace
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace EAS.MixedSobolev EAS.DataApproximation
open EAS.HomogeneousEmbedding EAS.HomogeneousInterpolation EAS.UniformTime
local notation "Pt" => EAS.MixedSobolev.Point
open scoped ENNReal Sobolev Topology

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1100000
variable {n k m : ℕ} {t : ℝ}




variable [NeZero n] (hk : (n : ℝ) < 2 * k) (hm : (n : ℝ) < 2 * m)
variable {σ : ℝ} (hk0 : 0 < k) (hm0 : 0 < m) (hs : 0 < σ) (hd : σ < n) (hε : 0 < ε)


attribute [local instance] stateNormed
local instance (n k : ℕ) (T : ℝ) : NormedSpace ℝ (Path (StateSpace n k) T) :=
  @pathNormed (StateSpace n k) _ (stateNormed n k) T

theorem viscous_smooth_data {Z : StateSpace n k} {u : Path (StateSpace n k) T}
    (hu : (easKernel hk0 hk hs hd hε).Solves hT (freePath hk ε T Z) u) :
    ∃ G : StateSpace n k → Path (StateSpace n k) T, G Z = u ∧
      ContDiffAt ℝ (⊤ : ℕ∞) G Z ∧
      ∀ᶠ W in 𝓝 Z, (easKernel hk0 hk hs hd hε).Solves hT (freePath hk ε T W) (G W) :=
  (easKernel hk0 hk hs hd hε).smooth_data hT (freeMap hk ε T) (z := Z) hu

theorem viscous_smooth_family {Z : Y → StateSpace n k} {u : Y → Path (StateSpace n k) T}
    {x : Y} (hz : ContDiffAt ℝ (⊤ : ℕ∞) Z x)
    (hu : ∀ᶠ y in 𝓝 x, (easKernel hk0 hk hs hd hε).Solves hT (freePath hk ε T (Z y)) (u y)) :
    ContDiffAt ℝ (⊤ : ℕ∞) u x :=
  (easKernel hk0 hk hs hd hε).data_family hT (freeMap hk ε T) hz hu

end
end EAS.Mild
#print axioms EAS.Mild.Kernel.smooth_data
#print axioms EAS.Mild.pathNormed
#print axioms EAS.Mild.Kernel.data_family
#print axioms EAS.Mild.viscous_smooth_data
#print axioms EAS.Mild.viscous_smooth_family