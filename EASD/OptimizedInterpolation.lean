import EASD.FrequencyGraphSplit
import PDE.Spaces.Sobolev.Inequalities.GagliardoNirenberg.FiniteRecursion
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

open Filter
open scoped Topology

namespace EAS.HomogeneousInterpolation

/-- Optimizing all positive geometric rescalings gives the homogeneous powers.
Perturbing both endpoints handles zero norms without dividing by zero. -/
theorem geometric_bound_of_scaled {A B D K θ : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hK : 0 ≤ K) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (h : ∀ r : ℝ, 0 < r → r ^ θ * D ≤ K * (A + r * B)) :
    D ≤ 2 * K * A ^ (1 - θ) * B ^ θ := by
  have hpert (ε : ℝ) (hε : 0 < ε) :
      D ≤ 2 * K * (A + ε) ^ (1 - θ) * (B + ε) ^ θ := by
    have ha : 0 < A + ε := by linarith
    have hb : 0 < B + ε := by linarith
    let r : ℝ := (A + ε) / (B + ε)
    have hr : 0 < r := div_pos ha hb
    have hs : A + r * B ≤ 2 * (A + ε) := by
      calc
        _ ≤ (A + ε) + r * (B + ε) :=
          add_le_add (by linarith) (mul_le_mul_of_nonneg_left (by linarith) hr.le)
        _ = _ := by dsimp only [r]; rw [div_mul_cancel₀ _ hb.ne']; ring
    have hid : r ^ θ * (2 * K * (A + ε) ^ (1 - θ) * (B + ε) ^ θ) =
        K * (2 * (A + ε)) := by
      dsimp only [r]
      rw [Real.div_rpow ha.le hb.le, Real.rpow_sub ha, Real.rpow_one]
      field_simp [(Real.rpow_pos_of_pos ha θ).ne', (Real.rpow_pos_of_pos hb θ).ne']
    apply (mul_le_mul_iff_right₀ (Real.rpow_pos_of_pos hr θ)).mp
    exact ((h r hr).trans (mul_le_mul_of_nonneg_left hs hK)).trans_eq hid.symm
  let ε : ℕ → ℝ := fun i => 1 / ((i : ℝ) + 1)
  have he : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have ha : Tendsto (fun i => A + ε i) atTop (𝓝 A) := by
    simpa only [add_zero] using tendsto_const_nhds.add he
  have hb : Tendsto (fun i => B + ε i) atTop (𝓝 B) := by
    simpa only [add_zero] using tendsto_const_nhds.add he
  have hlim : Tendsto (fun i => 2 * K * (A + ε i) ^ (1 - θ) * (B + ε i) ^ θ)
      atTop (𝓝 (2 * K * A ^ (1 - θ) * B ^ θ)) :=
    (tendsto_const_nhds.mul (ha.rpow_const (Or.inr (by linarith)))).mul
      (hb.rpow_const (Or.inr hθ0.le))
  exact ge_of_tendsto hlim (Eventually.of_forall fun i => hpert (ε i) (by dsimp [ε]; positivity))

/-- Adjacent-order interpolation with the homogeneous exponents j/k. The
constant depends only on the recursion coefficient and number of orders. -/
theorem exists_geometric_bound_of_adjacent {C : ℝ} (hC : 0 ≤ C) (k : ℕ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ X : ℕ → ℝ,
      (∀ j ≤ k, 0 ≤ X j) →
      (∀ j, 0 < j → j < k → X j ^ 2 ≤ C * X (j - 1) * X (j + 1)) →
      ∀ j, 0 < j → j < k →
        X j ≤ K * (X 0) ^ (1 - (j : ℝ) / k) * (X k) ^ ((j : ℝ) / k) := by
  obtain ⟨K, hK, hrec⟩ := SobolevSpace.GagliardoNirenberg.exists_constant_of_adjacent_sq_le hC k
  refine ⟨2 * K, by linarith, fun X hX hadj j hj hjk => ?_⟩
  have hk : 0 < (k : ℝ) := by exact_mod_cast (hj.trans hjk)
  apply geometric_bound_of_scaled (hX 0 (Nat.zero_le _)) (hX k le_rfl) (by linarith)
    (div_pos (by exact_mod_cast hj) hk) ((div_lt_one hk).mpr (by exact_mod_cast hjk))
  intro r hr
  let t : ℝ := r ^ (1 / (k : ℝ))
  have ht : 0 < t := Real.rpow_pos_of_pos hr _
  let W : ℕ → ℝ := fun l => t ^ l * X l
  have hW (l : ℕ) (hl : l ≤ k) : 0 ≤ W l := mul_nonneg (pow_nonneg ht.le _) (hX l hl)
  have hstep (l : ℕ) (hl : 0 < l) (hlk : l < k) :
      W l ^ 2 ≤ C * W (l - 1) * W (l + 1) := by
    have hp : (t ^ l) ^ 2 = t ^ (l - 1) * t ^ (l + 1) := by
      rw [← pow_mul, ← pow_add]
      congr 1
      omega
    dsimp only [W]
    rw [mul_pow]
    calc
      _ ≤ (t ^ l) ^ 2 * (C * X (l - 1) * X (l + 1)) :=
        mul_le_mul_of_nonneg_left (hadj l hl hlk) (sq_nonneg _)
      _ = _ := by rw [hp]; ring
  have heq (l : ℕ) : t ^ l = r ^ ((l : ℝ) / k) := by
    dsimp only [t]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]
    congr 1
    ring
  have hb := hrec W hW hstep j hjk.le
  have htop : t ^ k = r := by rw [heq, div_self hk.ne', Real.rpow_one]
  simpa only [W, pow_zero, one_mul, heq j, htop] using hb

end EAS.HomogeneousInterpolation

#print axioms EAS.HomogeneousInterpolation.geometric_bound_of_scaled
#print axioms EAS.HomogeneousInterpolation.exists_geometric_bound_of_adjacent
