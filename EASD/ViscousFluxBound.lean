import EASD.ViscousDensityWord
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
theorem finite_pair_control {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (B : Fin n → X →L[ℝ] X →L[ℝ] X)
    (P : X →L[ℝ] F) {M : ℝ} (hm : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖x‖ ≤ M → ‖P x‖ ≤ C ∧ ∀ i, ‖P (B i x x)‖ ≤ C := by
  let D := fun i => ‖P‖ * (‖B i‖ * M * M)
  have hd (i) : 0 ≤ D i := by unfold D; positivity
  refine ⟨‖P‖ * M + ∑ i, D i,add_nonneg (by positivity) (Finset.sum_nonneg fun i _ => hd i),?_⟩
  intro x hx
  constructor
  · exact (P.le_opNorm x).trans ((mul_le_mul_of_nonneg_left hx P.opNorm_nonneg).trans
      (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hd i)))
  intro i
  have hb : ‖B i x x‖ ≤ ‖B i‖ * M * M := ((B i).le_opNorm₂ _ _).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left hx (B i).opNorm_nonneg) hx (norm_nonneg _)
      (mul_nonneg (B i).opNorm_nonneg hm))
  exact (P.le_opNorm _).trans ((mul_le_mul_of_nonneg_left hb P.opNorm_nonneg).trans
    ((Finset.single_le_sum (f := D) (fun j _ => hd j) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left (by positivity))))

include hk in
theorem uniform_flux_control (M : ℝ) (hm : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : StateSpace n (k+1), ‖X‖ ≤ M →
      ‖densityHGraphCLM X.1‖ ≤ C ∧
      ∀ i, ‖densityHGraphCLM (stateFlux (orderBound hk) i X X).1‖ ≤ C :=
  @finite_pair_control n (StateSpace n (k+1)) (W^{k+1,2}(ℝ^n)) _ (stateNormed n (k+1)) _ _
    (stateFlux (orderBound hk)) (densityHGraphCLM.comp (ContinuousLinearMap.fst ℝ _ _)) M hm

end
end EAS.Mild
#print axioms EAS.Mild.finite_pair_control
#print axioms EAS.Mild.uniform_flux_control

