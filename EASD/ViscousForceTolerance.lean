import EASD.ViscousForceEstimate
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

variable {V M N : ℝ} {u v : Pt n → Pt n} {f g : Pt n → ℝ}
open Metric

include hs hd in
theorem force_tolerance (hV : 0 ≤ V) (M N : ℝ) (he : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ ∀ {R : ℝ} (x : Pt n), 0 < R → ‖x‖+1 ≤ 2*R →
      ∀ {u v : Pt n → Pt n} {f g : Pt n → ℝ},
      (∀ z, ‖u z‖ ≤ V) → (∀ z, ‖v z‖ ≤ V) →
      Continuous u → Continuous v → Integrable f → Integrable g →
      (∀ z, |f z| ≤ M) → (∀ z, |g z| ≤ M) →
      (∫ y, |f y|) ≤ N → (∫ y, |f y - g y|) ≤ d → tailMass R f ≤ d →
      (∀ y, ‖y‖ ≤ 2*R → |f y - g y| ≤ d) →
      (∀ y, ‖y‖ ≤ 2*R → ‖u y - v y‖ ≤ d) →
      ‖physicalAlignment σ f u x - physicalAlignment σ g v x‖ < ε := by
  let I := ∫ z : Pt n, nearKernel σ z
  let P := fun t : ℝ => (2*V) * (t*I+t) + (M*(t+t)*I+((t+t)*N+(2*V)*t))
  have hc : Continuous P := by unfold P; fun_prop
  have hp : P 0 < ε := by simpa [P] using he
  obtain ⟨l,hl⟩ := (((hc.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat).eventually
    (gt_mem_nhds hp)).exists
  let d := 1/((l:ℝ)+1)
  have hd' : 0 < d := by unfold d; positivity
  refine ⟨d,hd',?_⟩
  intro R x hR hx u v f g hu hv cu cv hf hg hM hG hn hl1 ht hρ hb
  apply (force_estimate hs hd x hR hx hu hv cu cv hf hg hM hG hd'.le hρ hb).trans_lt
  exact lt_of_le_of_lt (add_le_add
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl hl1) (by positivity))
    (add_le_add le_rfl (add_le_add (mul_le_mul_of_nonneg_left hn (by positivity))
      (mul_le_mul_of_nonneg_left ht (by positivity))))) hl

end
end EAS.Mild
#print axioms EAS.Mild.force_tolerance

