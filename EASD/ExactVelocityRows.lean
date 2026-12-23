import EASD.ExactDensity
open PDE
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace EAS.MixedSobolev EAS.DataApproximation
open EAS.HomogeneousEmbedding EAS.HomogeneousInterpolation
local notation "Pt" => EAS.MixedSobolev.Point
open scoped Gradient Laplacian ENNReal Sobolev Topology
namespace EAS.UniformTime
noncomputable section
variable {n k : ℕ}

theorem top_continuous : Continuous (top : VelocitySpace n k (Pt n) → ℝ) := by
  apply Real.continuous_sqrt.comp
  apply continuous_finsetSum
  intro i _
  exact ((continuous_apply _).comp (continuous_snd.comp continuous_subtype_val)).norm.pow 2

def rowIndex (p : Sym (Fin n) (k+1) × Fin n) : VelocityIndex n k :=
  (word p.1,p.2)

theorem rowIndex_injective : Function.Injective (rowIndex (n := n) (k := k)) := by
  intro a b he
  have h2 := congrArg Prod.snd he
  exact Prod.ext (word_injective (congrArg Prod.fst he)) h2

theorem selected_velocity_sq (U : ℝ → VField n k) (s : ℝ) :
    (∑ p, ‖velocitySlice U (rowIndex p) s‖ ^ 2) = top (U s)^2 := by
  rw [Fintype.sum_prod_type,top_sq]
  exact Finset.sum_congr rfl fun a _ => velocityRow_sq_sum ((U s).val.2 (word a))

variable [NeZero n] (hk0 : 0 < k) (hk : (n : ℝ) < 2 * k)

theorem velocity_source_sum :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ U F : VField n k,
    (∑ p : VelocityIndex n k, ‖velocityRowSource hk0 hk U F p‖) ≤
      velocityForceFactor n k * topWordEnergy F +
      C * weakJacobianSize hk U * topWordEnergy U := by
  obtain ⟨K,hK,hb⟩ := weak_velocity_commutator_energy hk0 hk
  refine ⟨n*K, by positivity, fun U F => ?_⟩
  let R := fun a => vectorWeakTransportRemainder hk0 hk a U U
  calc
    _ ≤ ∑ p : VelocityIndex n k, (topWordEnergy F + ‖R p.1‖) := by
      apply Finset.sum_le_sum
      intro p _
      exact (velocityRow_le _ _).trans ((norm_sub_le _ _).trans
        (add_le_add_left (velocityWord_le F _) _))
    _ = velocityForceFactor n k * topWordEnergy F + n * ∑ a, ‖R a‖ := by
      rw [Fintype.sum_prod_type]
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
        ← Finset.mul_sum,Finset.sum_add_distrib,velocityForceFactor]
      ring
    _ ≤ _ := by
      apply add_le_add_right
      simpa only [mul_assoc,R] using mul_le_mul_of_nonneg_left (hb U) (Nat.cast_nonneg (α := ℝ) n)

theorem velocity_rows (U : ℝ → VField n k) (F : VField n k) (t ε : ℝ) (hε : 0 ≤ ε)
    (h : ViscousVelocityRows hk0 hk U F t ε) :
    DifferentiableAt ℝ (fun s => top (U s)^2) t ∧
    deriv (fun s => top (U s)^2) t ≤ weakJacobianSize hk (U t) * top (U t)^2 +
      2 * (∑ p, ‖velocityRowSource hk0 hk (U t) F p‖) * top (U t) := by
  obtain ⟨W,V,hd,hbase,heq⟩ := h
  have hh := selected_energy rowIndex rowIndex_injective (densityVelocityCoefficients hk (U t))
    W (velocitySlice U) V (velocityRowSource hk0 hk (U t) F) t ε hε hd hbase heq
    (fun s => top (U s)) (selected_velocity_sq U) (Real.sqrt_nonneg _)
  exact ⟨hh.1, hh.2.trans (add_le_add_left (mul_le_mul_of_nonneg_right
    (densityVelocityCoefficients_div_bound hk (U t)) (sq_nonneg _)) _)⟩

end
end EAS.UniformTime
#print axioms EAS.UniformTime.top_continuous
#print axioms EAS.UniformTime.rowIndex_injective
#print axioms EAS.UniformTime.selected_velocity_sq
#print axioms EAS.UniformTime.velocity_source_sum
#print axioms EAS.UniformTime.velocity_rows
