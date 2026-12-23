import EASD.ViscousScalarJet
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

omit [NeZero n] in
theorem component_contract (i : Fin n) (U : VelocitySpace n m (Pt n)) :
    ‖mapHomogeneous (EuclideanSpace.proj i) U‖ ≤ ‖U‖ ∧
    ‖(mapHomogeneous (EuclideanSpace.proj i) U).val.1‖ ≤ ‖U.val.1‖ := by
  let L : Pt n →L[ℝ] ℝ := EuclideanSpace.proj i
  have ha := (mapHomogeneous_base_norm L U).trans
    (mul_le_of_le_one_left (norm_nonneg _) (euclidean_projection_norm_le_one i))
  refine ⟨max_le (ha.trans (le_max_left _ _)) ?_,ha⟩
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg U)).mpr
  intro a
  exact (mapHomogeneous_top_norm L U a).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (euclidean_projection_norm_le_one i)).trans
      ((norm_le_pi_norm U.val.2 a).trans (le_max_right _ _)))

include hk in
theorem velocity_jet_small (a : List (Fin n)) (ha : a.length ≤ 2)
    (M : ℝ) (he : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ ∀ (U : VField n (k+1)) (f : Pt n → Pt n),
      ContDiff ℝ (⊤ : ℕ∞) f → ⇑U.val.1 =ᵐ[volume] f → ‖U‖ ≤ M → ‖U.val.1‖ < d →
      ∀ i, ‖(iteratedPartialDeriv a f 0) i‖ < ε := by
  obtain ⟨d,hd,h⟩ := scalar_jet_small hk a ha M he
  refine ⟨d,hd,?_⟩
  intro U f hf hr hu hp i
  let L : Pt n →L[ℝ] ℝ := EuclideanSpace.proj i
  have hl : ⇑(mapHomogeneous L U).val.1 =ᵐ[volume] L ∘ f := by
    filter_upwards [L.coeFn_compLp U.val.1,hr] with x hx hy
    exact hx.trans (congrArg L hy)
  have hh := h _ _ (L.contDiff.comp hf) hl ((component_contract i U).1.trans hu)
    ((component_contract i U).2.trans_lt hp)
  rw [map_partials L hf] at hh
  exact hh

end
end EAS.Mild
#print axioms EAS.Mild.component_contract
#print axioms EAS.Mild.velocity_jet_small

