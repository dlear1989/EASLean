import EASD.StrongEquation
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

variable {Z : StateSpace n (k+1)} {hk : (n : ℝ) < 2 * k} {hs : 0 < σ} {hd : σ < n}
  {μ : Mollifier n} (b : TimedFamily hk hs hd μ Z)

variable {b : TimedFamily hk hs hd μ Z} (p : LocalExtraction b)

variable {p : LocalExtraction b} (w : BoundedLimit p)
open scoped NNReal

theorem density_caps (hk : (n : ℝ) < 2 * k) {M : ℝ} (hM : 0 ≤ M) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (U : VelocitySpace n (k+2) (Pt n)) (R : W^{k+1,2}(ℝ^n)),
    ‖U‖ ≤ M → ‖R‖ ≤ M →
    weakJacobianSize (orderBound hk) U * ‖R‖ +
      densityGradientSize hk R * topWordEnergy U ≤ B ∧
    weakJacobianSize (orderBound hk) U * ‖R‖ +
      ‖densityBoundedClass (orderBound hk) R‖ * topWordEnergy U ≤ B := by
  obtain ⟨J,hJ,hj⟩ := jacobian_bound (orderBound hk)
  obtain ⟨D,hD,hd⟩ := density_gradient_embedding_bound hk
  let L := Real.sqrt (Fintype.card (Fin (k+2) → Fin n) : ℝ) * M
  have hL : 0 ≤ L := by unfold L; positivity
  refine ⟨J*(M+L)*M+D*M*L,by positivity,fun U R hu hr => ?_⟩
  have he : topWordEnergy U ≤ L := topWordEnergy_le_uniform U hM
    (fun a => (norm_le_pi_norm _ a).trans ((norm_snd_le _).trans hu))
  have hh : weakJacobianSize (orderBound hk) U ≤ J*(M+L) := (hj U).trans
    (mul_le_mul_of_nonneg_left (add_le_add ((norm_fst_le _).trans hu) he) hJ)
  have hy := mul_le_mul hh hr (norm_nonneg _) (by positivity)
  have hx := (hd R).trans (mul_le_mul_of_nonneg_left hr hD)
  have hg : 0 ≤ densityGradientSize hk R := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have ht : 0 ≤ topWordEnergy U := Real.sqrt_nonneg _
  exact ⟨add_le_add hy (mul_le_mul ((le_add_of_nonneg_right (norm_nonneg _)).trans hx)
    he ht (by positivity)),add_le_add hy (mul_le_mul ((le_add_of_nonneg_left hg).trans hx)
    he ht (by positivity))⟩

end
end EAS.Mild
#print axioms EAS.Mild.density_caps

