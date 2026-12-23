import EASD.QuadraticTime
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace EAS.MixedSobolev EAS.DataApproximation
open EAS.HomogeneousEmbedding EAS.HomogeneousInterpolation
local notation "Pt" => EAS.MixedSobolev.Point
open scoped ENNReal Sobolev Topology
namespace EAS.UniformTime
noncomputable section
variable {n k : ℕ}

abbrev Flow (n k : ℕ) := VelocitySpace n (k+2) (Pt n)
abbrev Mass (n : ℕ) := Lp ℝ 1 (volume : Measure (Pt n))
abbrev Grad (n : ℕ) := Lp (Pt n) 1 (volume : Measure (Pt n))

/-- The density and velocity derivatives here are summed over ordered words. -/
def size (U : Flow n k) (S : W^{k+1,2}(ℝ^n)) (r : Mass n) (g : Grad n) :=
  1 + Real.sqrt (densityJetEnergy S) + ‖r‖ + ‖g‖ + ‖U.val.1‖ + topWordEnergy U

theorem size_bounds (U : Flow n k) (S : W^{k+1,2}(ℝ^n)) (r : Mass n) (g : Grad n) :
    let X := size U S r g
    1 ≤ X ∧ Real.sqrt (densityJetEnergy S) ≤ X ∧ ‖S‖ ≤ X ∧ ‖r‖ ≤ X ∧
    ‖g‖ ≤ X ∧ ‖U.val.1‖ + topWordEnergy U ≤ X ∧ ‖U.val.1‖ ≤ X ∧ topWordEnergy U ≤ X := by
  have he := Real.le_sqrt_of_sq_le (norm_sq_le_densityJetEnergy S)
  have ht : 0 ≤ topWordEnergy U := Real.sqrt_nonneg _
  have hs := norm_nonneg S
  have hr := norm_nonneg r
  have hg := norm_nonneg g
  have hu := norm_nonneg U.val.1
  dsimp only [size]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith

theorem size_continuous {U : ℝ → Flow n k} {S : ℝ → W^{k+1,2}(ℝ^n)}
    {r : ℝ → Mass n} {g : ℝ → Grad n} {I : Set ℝ}
    (hu : ContinuousOn U I) (hs : ContinuousOn S I)
    (hr : ContinuousOn r I) (hg : ContinuousOn g I) :
    ContinuousOn (fun s => size (U s) (S s) (r s) (g s)) I := by
  have hv : ContinuousOn (fun s => ‖(U s).val.1‖) I :=
    ((continuous_fst.comp continuous_subtype_val).comp_continuousOn hu).norm
  exact ((((continuousOn_const.add (Real.continuous_sqrt.comp_continuousOn
    (densityJetEnergy_continuous.comp_continuousOn hs))).add hr.norm).add hg.norm).add hv).add
      (topWordEnergy_continuous.comp_continuousOn hu)

theorem jacobian_bound [NeZero n] {m : ℕ} (hm : (n : ℝ) < 2 * m) :
    ∃ J : ℝ, 0 ≤ J ∧ ∀ U : VelocitySpace n (m+1) (Pt n),
      weakJacobianSize hm U ≤ J * (‖U.val.1‖ + topWordEnergy U) := by
  refine ⟨∑ i : Fin n, ∑ _j : Fin n, ‖homogeneousGradientBaseCLM hm i‖,
    Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun _ _ => (homogeneousGradientBaseCLM hm i).opNorm_nonneg)), fun U => ?_⟩
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  apply ((homogeneousGradientBaseCLM hm i).le_opNorm _).trans
  apply mul_le_mul_of_nonneg_left _ (homogeneousGradientBaseCLM hm i).opNorm_nonneg
  apply (velocity_norm_le_base_add_energy _).trans
  exact add_le_add ((mapHomogeneous_base_norm _ U).trans
    (mul_le_of_le_one_left (norm_nonneg _) (EAS.HomogeneousInterpolation.euclidean_projection_norm_le_one j)))
    (topWordEnergy_projection_le U j)

end
end EAS.UniformTime
#print axioms EAS.UniformTime.size_bounds
#print axioms EAS.UniformTime.size_continuous
#print axioms EAS.UniformTime.jacobian_bound
