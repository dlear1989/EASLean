import EASD.AlignmentGraphAverage

open MeasureTheory EAS.MixedSobolev SobolevSpace.Approximation SobolevSpace
open scoped ENNReal Sobolev
namespace EAS.HomogeneousInterpolation
noncomputable section
variable {n k : ℕ} [NeZero n] (hk0 : 0 < k) (hk : (n : ℝ) < 2 * k)

def nearGradientGraph (σ : ℝ) (U : VelocitySpace n (k+1) (Point n)) (R : W^{k,2}(ℝ^n))
    (i j : Fin n) : VelocitySpace n k ℝ :=
  -(∑ l : Fin n, nearGraphAverage hk0 hk U R l j (weightedPartial σ i l) (fun p => -(p.2 • p.1))) -
    nearGraphAverage hk0 hk U R i j (smoothNear σ) (fun _ => 0)

theorem nearGradientGraph_top {σ : ℝ} (hs : 0 ≤ σ) (hd : σ < n)
    (U : VelocitySpace n (k+1) (Point n)) (R : W^{k,2}(ℝ^n))
    (i j : Fin n) (a : Fin k → Fin n) :
    (nearGradientGraph hk0 hk σ U R i j).val.2 a = nearForceRow hk0 hk σ U R i j a := by
  change topProjection a (nearGradientGraph hk0 hk σ U R i j) = _
  unfold nearGradientGraph nearForceRow
  rw [map_sub, map_neg, map_sum,
    nearGraphAverage_top hk0 hk U R i j a (smoothNear_integrable hs hd).1 continuous_const]
  congr 2
  exact Finset.sum_congr rfl fun l _ =>
    nearGraphAverage_top hk0 hk U R l j a (weightedPartial_integrable hs hd i l)
      (continuous_snd.smul continuous_fst).neg

theorem nearGradientGraph_weak {σ : ℝ} (hs : 0 ≤ σ) (hd : σ < n)
    (U : VelocitySpace n (k+1) (Point n)) (R : W^{k,2}(ℝ^n))
    (i j : Fin n) (a : Fin k → Fin n) :
    VectorValued.HasWeakDerivativeOn ⊤ (List.ofFn a)
      (nearGradientGraph hk0 hk σ U R i j).val.1 (nearForceRow hk0 hk σ U R i j a) := by
  rw [← nearGradientGraph_top hk0 hk hs hd]
  exact (mem_graph_iff_weak _).mp (nearGradientGraph hk0 hk σ U R i j).property a

theorem nearGradientGraph_high {σ : ℝ} (hs : 0 ≤ σ) (hd : σ < n) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (U : VelocitySpace n (k+1) (Point n)) (R : W^{k,2}(ℝ^n))
      (i j : Fin n), topWordEnergy (nearGradientGraph hk0 hk σ U R i j) ≤
        Real.sqrt (Fintype.card (Fin k → Fin n) : ℝ) * (nearConstant σ i * (C * nearDataRate hk U R)) := by
  obtain ⟨C,hC,hb⟩ := nearForceRow_bound hk0 hk hs hd
  refine ⟨C,hC,fun U R i j => ?_⟩
  let B := nearConstant σ i * (C * nearDataRate hk U R)
  have he (a : Fin k → Fin n) : ‖(nearGradientGraph hk0 hk σ U R i j).val.2 a‖ ≤ B := by
    rw [nearGradientGraph_top hk0 hk hs hd]
    exact hb U R i j a
  have hB := (norm_nonneg _).trans (he (fun _ => i))
  unfold topWordEnergy
  apply (Real.sqrt_le_sqrt (Finset.sum_le_sum (s := Finset.univ)
    (fun a _ => pow_le_pow_left₀ (norm_nonneg _) (he a) 2))).trans
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hB]

end
end EAS.HomogeneousInterpolation
#print axioms EAS.HomogeneousInterpolation.nearGradientGraph_top
#print axioms EAS.HomogeneousInterpolation.nearGradientGraph_weak
#print axioms EAS.HomogeneousInterpolation.nearGradientGraph_high
