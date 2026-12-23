import EASD.ViscousSmoothData
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace EAS.Mild
noncomputable section
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
variable {T S a ε B : ℝ} (K : Kernel X ε B) (hT : 0 ≤ T) (hS : 0 ≤ S)
    (ha : 0 ≤ a) (he : a + S ≤ T)



theorem Kernel.data_limit (A : X →L[ℝ] Path X T) {z : X} {u : Path X T}
    (hu : K.Solves hT (A z) u) {W : ℕ → X} (hw : Tendsto W atTop (𝓝 z)) :
    ∃ v : ℕ → Path X T, Tendsto v atTop (𝓝 u) ∧
      ∀ᶠ j in atTop, K.Solves hT (A (W j)) (v j) := by
  obtain ⟨G,he,hg,hh⟩ := K.smooth_data hT A hu
  subst u
  exact ⟨G ∘ W,hg.continuousAt.tendsto.comp hw,hw.eventually hh⟩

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


theorem viscous_stability {Z : StateSpace n k} {u : Path (StateSpace n k) T}
    (hu : (easKernel hk0 hk hs hd hε).Solves hT (freePath hk ε T Z) u)
    {W : ℕ → StateSpace n k} (hw : Tendsto W atTop (𝓝 Z)) :
    ∃ v : ℕ → Path (StateSpace n k) T, Tendsto v atTop (𝓝 u) ∧
      ∀ᶠ j in atTop, (easKernel hk0 hk hs hd hε).Solves hT (freePath hk ε T (W j)) (v j) := by
  exact (easKernel hk0 hk hs hd hε).data_limit hT (freeMap hk ε T) (z := Z) hu hw

include hk in
theorem state_approximation (Z : StateSpace n k) (μ : Mollifier n) (δ : ℕ → ℝ)
    (hp : ∀ i, 0 < δ i) (hδ : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun j => mollifyState μ (hp j) Z) atTop (𝓝 Z) := by
  obtain ⟨b,hb,_,he⟩ := velocity_regular_representative (r := 1) (velocityExponent hk) Z.2
  exact mollifyState_tendsto μ Z b he hb δ hp hδ

theorem viscous_mollified_limit {Z : StateSpace n k} {u : Path (StateSpace n k) T}
    (hu : (easKernel hk0 hk hs hd hε).Solves hT (freePath hk ε T Z) u)
    (μ : Mollifier n) (δ : ℕ → ℝ) (hp : ∀ i, 0 < δ i) (hδ : Tendsto δ atTop (𝓝 0)) :
    ∃ v : ℕ → Path (StateSpace n k) T, Tendsto v atTop (𝓝 u) ∧
      ∀ᶠ j in atTop, (easKernel hk0 hk hs hd hε).Solves hT
        (freePath hk ε T (mollifyState μ (hp j) Z)) (v j) := by
  have hw := state_approximation hk Z μ δ hp hδ
  exact viscous_stability hT hk hk0 hs hd hε (Z := Z) (u := u) hu (W := fun j => mollifyState μ (hp j) Z) hw

end
end EAS.Mild
#print axioms EAS.Mild.Kernel.data_limit
#print axioms EAS.Mild.viscous_stability
#print axioms EAS.Mild.state_approximation
#print axioms EAS.Mild.viscous_mollified_limit