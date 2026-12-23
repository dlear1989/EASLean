import EASD.MildStatePoints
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


omit [NeZero n] in
theorem lift_point {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : X →L[ℝ] F)
    {f : Pt n → Path X T} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ∃ b : Pt n → Path F T, ContDiff ℝ (⊤ : ℕ∞) b ∧ ∀ x t, b x t = L (f x t) :=
  ⟨_,(L.compLeftContinuous ℝ (Icc (0:ℝ) T)).contDiff.comp hf,fun _ _ => rfl⟩

structure Spatial (u : Path (StateSpace n k) T) where
  R : Pt n → Path ℝ T
  V : Pt n → Path (Pt n) T
  smoothR : ContDiff ℝ (⊤ : ℕ∞) R
  smoothV : ContDiff ℝ (⊤ : ℕ∞) V
  repR : ∀ t, ⇑(massClass (u t).1) =ᵐ[volume] fun x => R x t
  repV : ∀ t, ⇑(u t).2.val.1 =ᵐ[volume] fun x => V x t

include hk in
theorem spatial_of_orbit {u : Path (StateSpace n k) T}
    (hu : ContDiff ℝ (⊤ : ℕ∞) (shiftPath u)) : Nonempty (Spatial u) := by
  obtain ⟨A,hA⟩ := density_point hk
  obtain ⟨B,hB⟩ := velocity_point hk
  obtain ⟨R,hr,her⟩ := @lift_point n T (StateSpace n k) ℝ _ (stateNormed n k) _ _ A _ hu
  obtain ⟨V,hv,hev⟩ := @lift_point n T (StateSpace n k) (Pt n) _ (stateNormed n k) _ _ B _ hu
  refine ⟨R,V,hr,hv,fun t => ?_,fun t => ?_⟩
  · simp only [her]
    exact hA (u t)
  · simp only [hev]
    exact hB (u t)

theorem spatial_mollified (Z : StateSpace n k) {u : Path (StateSpace n k) T}
    (hu : (easKernel hk0 hk hs hd hε).Solves hT (freePath hk ε T (mollifyState μ hδ Z)) u) :
    Nonempty (Spatial u) :=
  spatial_of_orbit hk (shiftPath_smooth hT hk hk0 hs hd hε μ hδ Z hu)

end
end EAS.Mild
#print axioms EAS.Mild.lift_point
#print axioms EAS.Mild.Spatial
#print axioms EAS.Mild.spatial_of_orbit
#print axioms EAS.Mild.spatial_mollified