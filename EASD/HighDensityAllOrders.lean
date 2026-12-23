import EASD.SobolevHomogeneousOperators
import EASD.LowDensityWeakTesting

open MeasureTheory SobolevSpace SobolevSpace.GraphSpace EAS.MixedSobolev
open EAS.HomogeneousInterpolation
open scoped ENNReal Sobolev

namespace EAS.HomogeneousEmbedding
noncomputable section

/-- A high-frequency commutator term at any positive reduced order s, built
from gradients of the ORIGINAL full Sobolev data. -/
def highDensitySplit {n k s : ℕ} [NeZero n] (hk : (n : ℝ) < 2 * k)
    (hs0 : 0 < s) (hs : s ≤ k) (j : Fin n) (q : List (Fin n) × List (Fin n))
    (H R : W^{k+1,2}(ℝ^n)) : Lp ℝ 2 (volume : Measure (Point n)) :=
  match q.1 with
  | [] => 0
  | i :: β => homogeneousLeibnizTermCLM hs0 β q.2
      (sobolevGradientHomogeneousCLM hk hs i H) (sobolevGradientHomogeneousCLM hk hs j R)

def highDensityWord {n k s : ℕ} [NeZero n] (hk : (n : ℝ) < 2 * k)
    (hs0 : 0 < s) (hs : s ≤ k) (α : List (Fin n)) (j : Fin n)
    (H R : W^{k+1,2}(ℝ^n)) : Lp ℝ 2 (volume : Measure (Point n)) :=
  ((transportSplits α).map (fun q => highDensitySplit hk hs0 hs j q H R)).sum

/-- The tame high-frequency bound at every derivative order between 2 and m,
without a false low-order dimension threshold or a lost derivative of rho. -/
theorem highDensityWord_bound {n k s : ℕ} [NeZero n]
    (hk : (n : ℝ) < 2 * k) (hs0 : 0 < s) (hs : s ≤ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (H R : W^{k+1,2}(ℝ^n)) (α : List (Fin n)), α.length = s + 1 →
      ∀ j : Fin n, ‖highDensityWord hk hs0 hs α j H R‖ ≤
        C * (densityGradientSize hk H * ‖R‖ + densityGradientSize hk R * ‖H‖) := by
  obtain ⟨K, hK, hb⟩ := homogeneousLeibnizTermCLM_bound (n := n) hs0
  refine ⟨(2 : ℝ) ^ (s + 1) * K, mul_nonneg (by positivity) (by linarith), fun H R α hα j => ?_⟩
  have hg (T : W^{k+1,2}(ℝ^n)) (i : Fin n) :
      ‖(sobolevGradientHomogeneousCLM hk hs i T).val.1‖ ≤ densityGradientSize hk T := by
    rw [sobolevGradientHomogeneousCLM_base]
    exact Finset.single_le_sum (s := Finset.univ) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
  have ht (q) (hq : q ∈ transportSplits α) :
      ‖highDensitySplit hk hs0 hs j q H R‖ ≤
        K * (densityGradientSize hk H * ‖R‖ + densityGradientSize hk R * ‖H‖) := by
    have hp := transportSplits_first_positive hq
    have hl := transportSplits_length hq
    rcases q with ⟨β, γ⟩
    cases β with
    | nil => simp at hp
    | cons i β =>
      have hs' : β.length + γ.length = s := by simp only [List.length_cons] at hl; omega
      have he := hb (sobolevGradientHomogeneousCLM hk hs i H)
        (sobolevGradientHomogeneousCLM hk hs j R) ‖H‖ ‖R‖ (norm_nonneg H) (norm_nonneg R)
        (sobolevGradientHomogeneousCLM_top_bound hk hs i H)
        (sobolevGradientHomogeneousCLM_top_bound hk hs j R) β γ hs'
      apply he.trans
      apply mul_le_mul_of_nonneg_left _ (by linarith : 0 ≤ K)
      exact add_le_add (mul_le_mul_of_nonneg_right (hg H i) (norm_nonneg R))
        (mul_le_mul_of_nonneg_right (hg R j) (norm_nonneg H))
  apply (norm_list_sum_bound (transportSplits α) (fun q => highDensitySplit hk hs0 hs j q H R) _ ht).trans
  have hn : 0 ≤ K * (densityGradientSize hk H * ‖R‖ + densityGradientSize hk R * ‖H‖) := by
    apply mul_nonneg (by linarith)
    apply add_nonneg <;> apply mul_nonneg (Finset.sum_nonneg (fun _ _ => norm_nonneg _)) (norm_nonneg _)
  calc
    _ ≤ (2 : ℝ) ^ (s + 1) * (K * (densityGradientSize hk H * ‖R‖ + densityGradientSize hk R * ‖H‖)) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (hα ▸ transportSplits_card_le α)) hn
    _ = _ := by ring

/-- Joint continuity allows the commutator to pass to the original weak data. -/
theorem highDensityWord_continuous {n k s : ℕ} [NeZero n]
    (hk : (n : ℝ) < 2 * k) (hs0 : 0 < s) (hs : s ≤ k)
    (α : List (Fin n)) (j : Fin n) :
    Continuous (fun p : W^{k+1,2}(ℝ^n) × W^{k+1,2}(ℝ^n) => highDensityWord hk hs0 hs α j p.1 p.2) := by
  have ht (q : List (Fin n) × List (Fin n)) :
      Continuous (fun p : W^{k+1,2}(ℝ^n) × W^{k+1,2}(ℝ^n) => highDensitySplit hk hs0 hs j q p.1 p.2) := by
    rcases q with ⟨β, γ⟩
    cases β with
    | nil => exact continuous_const
    | cons i β =>
      exact (homogeneousLeibnizTermCLM_continuous hs0 β γ).comp
        (((sobolevGradientHomogeneousCLM hk hs i).continuous.comp continuous_fst).prodMk
          ((sobolevGradientHomogeneousCLM hk hs j).continuous.comp continuous_snd))
  have hsum (qs : List (List (Fin n) × List (Fin n))) :
      Continuous (fun p : W^{k+1,2}(ℝ^n) × W^{k+1,2}(ℝ^n) =>
        (qs.map (fun q => highDensitySplit hk hs0 hs j q p.1 p.2)).sum) := by
    induction qs with
    | nil => exact continuous_const
    | cons q qs ih => simpa only [List.map_cons, List.sum_cons] using (ht q).fun_add ih
  exact hsum _

end
end EAS.HomogeneousEmbedding

#print axioms EAS.HomogeneousEmbedding.highDensityWord_bound
#print axioms EAS.HomogeneousEmbedding.highDensityWord_continuous
