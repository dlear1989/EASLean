import EASD.ViscousWeakModulus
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

include hk in
theorem sobolev_point :
    ∃ L : W^{k,2}(ℝ^n) →L[ℝ] ℝ, ∀ U (f : Pt n → ℝ), Continuous f →
      baseRepresentative U =ᵐ[volume] f → L U = f 0 := by
  have hr (U : W^{k,2}(ℝ^n)) : ∃ f : Pt n → ℝ, Continuous f ∧
      ⇑(sobolevBoundedBaseCLM hk U) =ᵐ[volume] f := by
    obtain ⟨f,hf,he⟩ := EAS.FrequencyDecomposition.sobolev_uniform_representative hk
      (toRepresentative U)
    exact ⟨f,hf.continuous,(sobolevBoundedBaseCLM_ae hk U).trans he⟩
  obtain ⟨L,hL⟩ := point_map (sobolevBoundedBaseCLM hk) hr
  exact ⟨L,fun U f hf he => hL U f hf ((sobolevBoundedBaseCLM_ae hk U).trans he)⟩

include hk in
theorem sobolev_jet (a : List (Fin n)) (ha : a.length+k ≤ m) :
    ∃ L : W^{m,2}(ℝ^n) →L[ℝ] ℝ, ∀ U (f : Pt n → ℝ), ContDiff ℝ (⊤ : ℕ∞) f →
      baseRepresentative U =ᵐ[volume] f → L U = iteratedPartialDeriv a f 0 := by
  obtain ⟨L,hL⟩ := sobolev_point hk
  refine ⟨L.comp (derivativeWordCLM a ha),?_⟩
  intro U f hf he
  apply hL _ _ (contDiff_top_iteratedPartialDeriv hf a).continuous
  have hw := wordCoordinate_smooth_ae U f hf he a (by omega)
  change ⇑(wkpBaseCoordinateCLM (GraphSpace.derivativeWordCLM a ha U)) =ᵐ[volume] _
  simpa only [wordCoordinateCLM_of_le a (show a.length ≤ m by omega),
    wkpBaseCoordinateCLM,wkpCoordinateCLM_apply,derivativeWordCLM_apply,
    derivativeWordIndex_baseIndex] using hw

end
end EAS.Mild
#print axioms EAS.Mild.sobolev_point
#print axioms EAS.Mild.sobolev_jet

