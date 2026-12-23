import EASD.MildHigherRate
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


omit [NeZero n] in
theorem density_nil (R : W^{m,2}(ℝ^n)) :
    ⇑(sobolevWordVolumeCLM [] R) =ᵐ[volume] baseRepresentative R := by
  simpa only [sobolevWordVolumeCLM, ContinuousLinearMap.comp_apply, wordCoordinateCLM_of_le []
    (by simp), wkpCoordinateCLM_apply, derivIndexOfList_nil, baseRepresentative] using
    wholeSpaceRowCLM_ae 2 (wordCoordinateCLM m [] R)

omit [NeZero n] in
theorem lap_smooth (R : W^{m+2,2}(ℝ^n)) {f : Pt n → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hr : baseRepresentative R =ᵐ[volume] f) :
    ⇑(sobolevWordVolumeCLM [] (regularizedDensityLaplacianCLM R)) =ᵐ[volume]
      PDE.laplacian f := by
  refine (density_nil _).trans ?_
  let S := lowerOrderCLM (show 2 ≤ m+2 by omega) R
  have he : baseRepresentative S =ᵐ[volume] f := by
    rw [show baseRepresentative S = baseRepresentative R from baseRepresentative_lowerOrderCLM _ _]
    exact hr
  have hh (i : Fin n) : ⇑(S.val (pairDerivIndex n i i)) =ᵐ[volume]
      iteratedPartialDeriv [i,i] f := by
    have h := wordCoordinate_smooth_ae S f hf he [i,i] (by simp)
    simpa only [wordCoordinateCLM_of_le [i,i] (show [i,i].length ≤ 2 by simp), wkpCoordinateCLM_apply,
      derivIndexOfList_pair,secondDerivIndex_two] using h
  have hL : wkpBaseCoordinateCLM (regularizedDensityLaplacianCLM R) = wkpLaplacianCLM S :=
    higherOrderLaplacianCLM_base le_rfl R
  change ⇑(wkpBaseCoordinateCLM (regularizedDensityLaplacianCLM R)) =ᵐ[volume] _
  rw [hL]
  have ha := wkpLaplacianCLM_coeFn S
  simp only [domainMeasure,Measure.restrict_univ] at ha
  refine ha.trans ?_
  filter_upwards [ae_all_iff.mpr hh] with x hx
  exact Finset.sum_congr rfl fun i _ => hx i

end
end EAS.Mild
#print axioms EAS.Mild.density_nil
#print axioms EAS.Mild.lap_smooth

