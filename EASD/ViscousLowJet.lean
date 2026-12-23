import EASD.ViscousDensityJet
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

open FourierTransform
open scoped SchwartzMap
def lowReal (u : HeatLp n ∞ ℝ) := realLowCutoff cutoffSchwartz (Complex.ofRealCLM.compLp u)

omit [NeZero n] in
theorem low_jet_bound (a : List (Fin n)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : HeatLp n ∞ ℝ) (x : Pt n),
      ‖iteratedPartialDeriv a (lowReal u) x‖ ≤ C * ‖u‖ := by
  let χ : 𝓢(Pt n, ℂ) := cutoffSchwartz
  obtain ⟨C,hC,hb⟩ := schwartz_convolution_derivative_operator_bound a.length
    (ContinuousLinearMap.mul ℝ ℂ) (𝓕⁻ χ)
  refine ⟨‖Complex.reCLM‖*C, mul_nonneg (ContinuousLinearMap.opNorm_nonneg _) hC,?_⟩
  intro u x
  let g := Complex.ofRealCLM.compLp u
  have hg : ‖g‖ ≤ ‖u‖ := by simpa [g] using Complex.ofRealCLM.norm_compLp_le u
  have hs := SchwartzMap.contDiff_convolution (ContinuousLinearMap.mul ℝ ℂ) (𝓕⁻ χ)
    (PDE.integrable_polynomialWeight_smul_of_memLp le_top (Lp.memLp g))
  calc
    _ ≤ ‖iteratedFDeriv ℝ a.length (realLowCutoff χ g) x‖ :=
      PDE.norm_iteratedPartialDeriv_le_norm_iteratedFDeriv a
        ((realLowCutoff_smooth χ g).contDiffAt.of_le (by simp))
    _ ≤ ‖Complex.reCLM‖ * ‖iteratedFDeriv ℝ a.length
        ((𝓕⁻ χ : 𝓢(Pt n, ℂ)) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] g) x‖ :=
      Complex.reCLM.norm_iteratedFDeriv_comp_left hs.contDiffAt (by simp)
    _ ≤ ‖Complex.reCLM‖ * (C * ‖u‖) := mul_le_mul_of_nonneg_left
      ((hb g x).trans (mul_le_mul_of_nonneg_left hg hC)) (norm_nonneg _)
    _ = _ := (mul_assoc _ _ _).symm

theorem hSup_injective : Function.Injective (sobolevBoundedBaseCLM hk) := by
  intro U V h
  apply wkpBaseCoordinateCLM_injective isOpen_univ
  apply Lp.ext
  simp only [domainMeasure,Measure.restrict_univ]
  exact (sobolevBoundedBaseCLM_ae hk U).symm.trans (h.symm ▸ sobolevBoundedBaseCLM_ae hk V)

end
end EAS.Mild
#print axioms EAS.Mild.low_jet_bound
#print axioms EAS.Mild.hSup_injective

