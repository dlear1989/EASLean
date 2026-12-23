import EASD.SobolevUniform
import EASD.SchwartzLowFrequency

open MeasureTheory SobolevSpace
open scoped ENNReal Convolution SchwartzMap

namespace EAS.FrequencyDecomposition
noncomputable section

/-- The manuscript's low/high decomposition implies the needed uniformly
continuous representative. The construction of the high-frequency Hk part
from homogeneous derivatives remains a separate theorem. -/
theorem uniform_representative_of_split {n k : ℕ} (hk : (n : ℝ) < 2 * k)
    (f : Lp ℝ ⊤ (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (K : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) (v : GlobalSobolevSpace n k 2)
    (hsplit : (f : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume]
      fun x => (K ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] f) x + v.toFun x) :
    ∃ b : EuclideanSpace ℝ (Fin n) → ℝ,
      UniformContinuous b ∧ (f : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume] b := by
  obtain ⟨high, hh, hv⟩ := sobolev_uniform_representative hk v
  refine ⟨fun x => (K ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] f) x + high x,
    (schwartz_convolution_uniform (ContinuousLinearMap.mul ℝ ℝ) K f).add hh, ?_⟩
  filter_upwards [hsplit, hv] with x hx hy
  exact hx.trans (congrArg (fun q => (K ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] f) x + q) hy)

/-- Finite coordinate representatives assemble into a uniformly continuous
Euclidean vector representative, preserving the original velocity a.e. -/
theorem vector_uniform_representative {n : ℕ}
    (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (h : ∀ j : Fin n, ∃ b : EuclideanSpace ℝ (Fin n) → ℝ,
      UniformContinuous b ∧ (fun x => u x j) =ᵐ[volume] b) :
    ∃ b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      UniformContinuous b ∧ u =ᵐ[volume] b := by
  choose b hb hae using h
  let w : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun x => WithLp.toLp 2 (fun j => b j x)
  have hw : UniformContinuous w :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm.toContinuousLinearMap.uniformContinuous.comp
      (uniformContinuous_pi.mpr hb)
  refine ⟨w, hw, ?_⟩
  filter_upwards [ae_all_iff.mpr hae] with x hx
  ext j
  exact hx j

end
end EAS.FrequencyDecomposition

#print axioms EAS.FrequencyDecomposition.uniform_representative_of_split
#print axioms EAS.FrequencyDecomposition.vector_uniform_representative
