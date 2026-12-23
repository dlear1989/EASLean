import EASD.ViscousMildLocal
import PDE.Spaces.Sobolev.Approximation.Convolution.HigherOrder
open SobolevSpace.Approximation Filter
open PDE HeatEquation.WholeSpace
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace EAS.MixedSobolev EAS.DataApproximation
open EAS.HomogeneousEmbedding EAS.HomogeneousInterpolation EAS.UniformTime
local notation "Pt" => EAS.MixedSobolev.Point
open scoped ENNReal Sobolev Topology
namespace EAS.Mild
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 650000
variable {n k m : ℕ} {t : ℝ}


open scoped Convolution
variable (μ : Mollifier n) {δ : ℝ} (hδ : 0 < δ)

include hδ in
theorem mollified_L2_derivatives {f : Pt n → ℝ} (hf : MemLp f 2 volume)
    (α : List (Fin n)) :
    MemLp (iteratedPartialDeriv α (mollifyVector μ δ f)) 2 volume := by
  rw [mollifyVector_real]
  change MemLp (iteratedPartialDeriv α ((scaled μ δ) ⋆ f)) 2 volume
  rw [iteratedPartialDeriv_convolution_left (scaled_contDiff μ) (scaled_hasCompactSupport μ hδ)
    (hf.locallyIntegrable (by norm_num))]
  exact PDE.Analysis.memLp_convolution_two (integrable_iteratedPartialDeriv_of_contDiff_compact
    (scaled_contDiff μ) (scaled_hasCompactSupport μ hδ) α) hf

include hδ in
theorem mollified_top (U : VelocitySpace n k ℝ) (α : List (Fin n)) (ha : k ≤ α.length) :
    MemLp (iteratedPartialDeriv α (mollifyVector μ δ U.val.1)) 2 volume := by
  let β := α.take (α.length-k)
  let γ := α.drop (α.length-k)
  have he : α = β ++ γ := (List.take_append_drop _ _).symm
  have hl : γ.length = k := by simp only [γ,List.length_drop]; omega
  obtain ⟨a,ha'⟩ : ∃ a : Fin k → Fin n, List.ofFn a = γ := by
    generalize γ = l at hl ⊢
    subst k
    exact ⟨l.get,List.ofFn_get l⟩
  have hw := (mem_graph_iff_weak U.val).mp U.property a
  have hd := VectorValued.iteratedPartialDeriv_mollifyVector_eq μ hδ hw
  rw [he, ← ha']
  have hh : iteratedPartialDeriv (β ++ List.ofFn a) (mollifyVector μ δ U.val.1) =
      iteratedPartialDeriv β (mollifyVector μ δ (U.val.2 a)) := by
    rw [← hd]
    exact funext (iteratedPartialDeriv_append _ _ _)
  rw [hh]
  exact mollified_L2_derivatives μ hδ (Lp.memLp _) _

end
end EAS.Mild
#print axioms EAS.Mild.mollified_L2_derivatives
#print axioms EAS.Mild.mollified_top