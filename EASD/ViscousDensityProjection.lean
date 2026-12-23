import EASD.ViscousSobolevPoint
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
variable {σ δ : ℝ} (hs : 0 < σ) (hd : σ < n) (hε : 0 < ε)
    (μ : Mollifier n) (hδ : 0 < δ)
    {u : Path (StateSpace n (k+1)) T} {v : Path (StateSpace n (k+1)) T}

def hBase (n m : ℕ) : W^{m,2}(ℝ^n) →L[ℝ] HeatLp n 2 ℝ :=
  toVolume.toContinuousLinearMap.comp wkpBaseCoordinateCLM

omit [NeZero n] in
theorem hBase_injective : Function.Injective (hBase n m) :=
  fun _ _ h => wkpBaseCoordinateCLM_injective isOpen_univ ((toVolume (n:=n) (p:=2) (F:=ℝ)).injective h)

def fullR (n k : ℕ) : StateSpace n (k+1) →L[ℝ] W^{k+1,2}(ℝ^n) :=
  densityHGraphCLM.comp (ContinuousLinearMap.fst ℝ _ _)

def weakR (n k : ℕ) := (hBase n (k+1)).comp (fullR n k)

omit [NeZero n] in
theorem weakR_lower (X : StateSpace n (k+1)) :
    weakR n k X = hBase n (k-1) (lowDensity n k (k-1) (by omega) X) := by
  change toVolume (wkpBaseCoordinateCLM (fullR n k X)) =
    toVolume (wkpBaseCoordinateCLM (lowerOrderCLM (by omega : k-1 ≤ k+1) (fullR n k X)))
  rw [wkpBaseCoordinateCLM_lowerOrderCLM]

omit [NeZero n] in
theorem shifted_density_ae (X : StateSpace n (k+1)) (a : Pt n) :
    baseRepresentative (fullR n k (shiftState X a)) =ᵐ[volume]
      translate a (baseRepresentative (fullR n k X)) :=
  shiftSob_ae a X.1.val.1 (baseIndex n (k+1))

omit [NeZero n] in
theorem weakR_shift (X : StateSpace n (k+1)) (a : Pt n) :
    weakR n k (shiftState X a) = shiftLp 2 a (weakR n k X) := by
  apply Lp.ext
  exact (toVolume_ae _).trans ((shifted_density_ae X a).trans
    ((translate_ae a (toVolume_ae _).symm).trans (shift_ae a _).symm))

end
end EAS.Mild
#print axioms EAS.Mild.hBase_injective
#print axioms EAS.Mild.weakR_lower
#print axioms EAS.Mild.shifted_density_ae
#print axioms EAS.Mild.weakR_shift

