import EASD.ViscousVelocityBound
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

def lowDensity (n k r : ℕ) (h : r ≤ k+1) :
    StateSpace n (k+1) →L[ℝ] W^{r,2}(ℝ^n) :=
  (lowerOrderCLM h).comp (densityHGraphCLM.comp (ContinuousLinearMap.fst ℝ _ _))

include hk in
theorem low_word {r : ℕ} (hr : r ≤ k+1) (hu : ContDiff ℝ (⊤ : ℕ∞) (shiftPath u))
    (s : Icc (0:ℝ) T) (a : List (Fin n)) (ha : a.length+r ≤ k+1) :
    lowDensity n k r hr (derivativePath u a s) =
      derivativeWordCLM a ha (densityHGraphCLM (u s).1) := by
  let q := Classical.choice (spatial_of_orbit (orderBound hk) hu)
  have he := wordCoordinate_smooth_ae (densityHGraphCLM (u s).1) _ (eval_spatial q.smoothR s)
    ((mass_base _).symm.trans (q.repR s)) a (by omega)
  apply wkpBaseCoordinateCLM_injective isOpen_univ
  apply Lp.ext
  change baseRepresentative (lowerOrderCLM hr (densityHGraphCLM (derivativePath u a s).1)) =ᵐ[domainMeasure n univ] _
  rw [baseRepresentative_lowerOrderCLM]
  simp only [domainMeasure,Measure.restrict_univ]
  refine ((mass_base _).symm.trans (density_derivative (orderBound hk) hu q s a)).trans ?_
  simpa only [wordCoordinateCLM_of_le a (show a.length ≤ k+1 by omega),wkpBaseCoordinateCLM,
    wkpCoordinateCLM_apply,derivativeWordCLM_apply,derivativeWordIndex_baseIndex] using he.symm

include hk in
theorem low_word_bound {r : ℕ} (hr : r ≤ k+1) (hu : ContDiff ℝ (⊤ : ℕ∞) (shiftPath u))
    (s : Icc (0:ℝ) T) (a : List (Fin n)) (ha : a.length+r ≤ k+1) :
    ‖lowDensity n k r hr (derivativePath u a s)‖ ≤ ‖densityHGraphCLM (u s).1‖ := by
  rw [low_word hk hr hu s a ha]
  exact norm_derivativeWordCLM_apply_le a ha _

end
end EAS.Mild
#print axioms EAS.Mild.lowDensity
#print axioms EAS.Mild.low_word
#print axioms EAS.Mild.low_word_bound

