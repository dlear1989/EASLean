import EASD.MildFluxComponent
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
variable {T ε : ℝ} (hT : 0 ≤ T) [NeZero n] (hk : (n : ℝ) < 2 * k)
variable {u : Path (StateSpace n k) T}
variable {Z W : StateSpace n k}
variable {σ δ : ℝ} (hk0 : 0 < k) (hs : 0 < σ) (hd : σ < n) (hε : 0 < ε)
    (μ : Mollifier n) (hδ : 0 < δ) {v : Path (StateSpace n k) T}

section
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
def pathProduct (T : ℝ) (L : X →L[ℝ] X →L[ℝ] X) : Path X T →L[ℝ] Path X T →L[ℝ] Path X T := by
  let f := fun u v : Path X T => (⟨fun s => L (u s) (v s),
    (L.continuous.comp u.continuous).clm_apply v.continuous⟩ : Path X T)
  let A : Path X T →ₗ[ℝ] Path X T →ₗ[ℝ] Path X T :=
    LinearMap.mk₂ ℝ f
      (by intro u v w; ext s; simp [f])
      (by intro r u w; ext s; simp [f])
      (by intro u v w; ext s; simp [f])
      (by intro r u w; ext s; simp [f])
  refine LinearMap.mkContinuous₂ A ‖L‖ ?_
  intro u v
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro s
  exact (L.le_opNorm₂ (u s) (v s)).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left (u.norm_coe_le_norm s) L.opNorm_nonneg)
      (v.norm_coe_le_norm s) (norm_nonneg _) (by positivity))

omit [NeZero n] in
theorem applied_pair (L : X →L[ℝ] X →L[ℝ] X) {f g : Pt n → X}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ContDiff ℝ (⊤ : ℕ∞) fun a => L (f a) (g a) :=
  (L.contDiff.comp hf).clm_apply hg

omit [NeZero n] in
theorem pathProduct_smooth (L : X →L[ℝ] X →L[ℝ] X) {f g : Pt n → Path X T}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ContDiff ℝ (⊤ : ℕ∞) fun a => pathProduct T L (f a) (g a) :=
  @applied_pair n (Path X T) _ _ (pathProduct T L) f g hf hg
end

def stateProduct (L : StateSpace n k →L[ℝ] StateSpace n k →L[ℝ] StateSpace n k) :=
  @pathProduct (StateSpace n k) _ (stateNormed n k) T L

omit [NeZero n] in
theorem product_orbit (L : StateSpace n k →L[ℝ] StateSpace n k →L[ℝ] StateSpace n k)
    (he : ∀ a X Y, shiftState (L X Y) a = L (shiftState X a) (shiftState Y a))
    (hu : ContDiff ℝ (⊤ : ℕ∞) (shiftPath u))
    (hv : ContDiff ℝ (⊤ : ℕ∞) (shiftPath v)) :
    ContDiff ℝ (⊤ : ℕ∞) (shiftPath (stateProduct L u v)) := by
  have hh : shiftPath (stateProduct L u v) =
      fun a => stateProduct L (shiftPath u a) (shiftPath v a) :=
    funext fun a => ContinuousMap.ext fun s => he a (u s) (v s)
  rw [hh]
  exact @pathProduct_smooth n T (StateSpace n k) _ (stateNormed n k)
    L (shiftPath u) (shiftPath v) hu hv

end
end EAS.Mild
#print axioms EAS.Mild.pathProduct
#print axioms EAS.Mild.pathProduct_smooth
#print axioms EAS.Mild.stateProduct
#print axioms EAS.Mild.product_orbit