import EASD.FarVector
open MeasureTheory Metric Set SobolevSpace.Approximation PDE
open scoped Topology
namespace EAS.HomogeneousInterpolation
noncomputable section
variable {n : ℕ} {σ : ℝ}
open EAS.MixedSobolev
open scoped ENNReal
open SobolevSpace SobolevSpace.GraphSpace
open scoped Sobolev
variable {k : ℕ}
variable [NeZero n] (hk0 : 0 < k) (hk : (n : ℝ) < 2 * k)

def farDataRate (U : VelocitySpace n k (Point n)) (ρ : Point n → ℝ) :=
  (∫ y, |ρ y|) * (‖U.val.1‖ + topWordEnergy U)

set_option maxHeartbeats 850000 in
include hk in
theorem far_physical_energy (hs : 0 < σ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (U : VelocitySpace n (k+1) (Point n))
      (ρ : Point n → ℝ) (u : Point n → Point n),
      Integrable ρ → Measurable ρ → Continuous u → (U.val.1 : Point n → Point n) =ᵐ[volume] u →
      ∃ Z : VelocitySpace n (k+1) (Point n),
        (Z.val.1 : Point n → Point n) =ᵐ[volume] farVector σ ρ u ∧
        topWordEnergy Z ≤ C * farDataRate U ρ := by
  have hk' : (n : ℝ) < 2 * (k+1 : ℕ) := by push_cast; linarith
  obtain ⟨K,hK,_⟩ := far_kernel_graph hk hs
  obtain ⟨C,hC,hb⟩ := farEntry_bound (Nat.succ_pos k) hk' K
  let N := Real.sqrt (Fintype.card (Fin (k+1) → Fin n) : ℝ)
  have hn : 0 ≤ N := Real.sqrt_nonneg _
  refine ⟨N * (n * C), by positivity, fun U ρ u hi hm hc he => ?_⟩
  let P := fun j : Fin n => (EuclideanSpace.proj j : Point n →L[ℝ] ℝ)
  let V := fun j => mapHomogeneous (P j) U
  let v := fun j (y : Point n) => P j (u y)
  let S := fun j => farEntry (Nat.succ_pos k) hk' K (V j) ρ (v j)
  have hv (j : Fin n) : ((V j).val.1 : Point n → ℝ) =ᵐ[volume] v j := by
    filter_upwards [(P j).coeFn_compLp U.val.1,he] with y hy hy'
    exact hy.trans (congrArg (P j) hy')
  have hv' (j : Fin n) : Continuous (v j) := (P j).continuous.comp hc
  refine ⟨assembleAxes S,assembleAxes_ae S _ ?_,?_⟩
  · intro j
    apply (farEntry_ae (Nat.succ_pos k) hk' hs K (V j) hK ρ (v j) hi hm (hv' j) (hv j)).trans
    exact Filter.Eventually.of_forall fun x =>
      (farVector_component hs hi hc (continuous_class_bound _ hc he) x j).symm
  have hp : 0 ≤ ∫ y, |ρ y| := integral_nonneg fun _ => abs_nonneg _
  have hrow (a : Fin (k+1) → Fin n) :
      ‖(assembleAxes S).val.2 a‖ ≤ n * (C * (∫ y, |ρ y|) * ‖U‖) := by
    apply (assembleAxes_top S a).trans
    calc
      _ ≤ ∑ _j : Fin n, C * (∫ y, |ρ y|) * ‖U‖ := by
        apply Finset.sum_le_sum
        intro j _
        exact (graph_word_le (S j) a).trans ((hb (V j) ρ (v j) hi (hv' j) (hv j)).trans
          (mul_le_mul_of_nonneg_left (graph_projection_le U j) (mul_nonneg hC hp)))
      _ = _ := by simp
  apply (topWordEnergy_le_uniform _ (by positivity) hrow).trans
  change N * _ ≤ _
  unfold farDataRate
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (velocity_norm_le_base_add_energy U) hp)
      (show 0 ≤ N * (n * C) by positivity))
  exact le_of_eq (by ring)

end
end EAS.HomogeneousInterpolation
#print axioms EAS.HomogeneousInterpolation.far_physical_energy
