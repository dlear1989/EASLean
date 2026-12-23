import EASD.AlignmentNearTest

open MeasureTheory EAS.MixedSobolev SobolevSpace.Approximation SobolevSpace
open scoped ENNReal Sobolev
namespace EAS.HomogeneousInterpolation
noncomputable section
variable {n k : ℕ} [NeZero n] (hk0 : 0 < k) (hk : (n : ℝ) < 2 * k)

open SobolevSpace.VectorValued

omit [NeZero n] in
theorem lift_gradient_rows (f : Lp ℝ ∞ (volume : Measure (Point n)))
    (G : Fin n → VelocitySpace n k ℝ)
    (h : ∀ i (φ : Test n), testPairing ∞ (iteratedPartialDerivTest [i] φ) f =
      -testPairing ∞ φ (G i).val.1) :
    (f, fun a : Fin (k+1) → Fin n => (G (a 0)).val.2 (Fin.tail a)) ∈ graph n (k+1) ℝ := by
  apply (mem_graph _).mpr
  intro a φ
  let b : Fin k → Fin n := Fin.tail a
  let ψ := iteratedPartialDerivTest (List.ofFn b) φ
  have he := (mem_graph _).mp (G (a 0)).property b φ
  change testPairing ∞ ψ (G (a 0)).val.1 -
    (-1:ℝ)^k • testPairing 2 φ ((G (a 0)).val.2 b) = 0 at he
  change testPairing ∞ (iteratedPartialDerivTest (List.ofFn a) φ) f -
    (-1:ℝ)^(k+1) • testPairing 2 φ ((G (a 0)).val.2 b) = 0
  have ht : iteratedPartialDerivTest (List.ofFn a) φ = iteratedPartialDerivTest [a 0] ψ := by
    rw [List.ofFn_succ]
    rfl
  rw [ht, h, sub_eq_zero.mp he, pow_succ, smul_eq_mul, smul_eq_mul]
  ring

def NearGradientIdentity (hk : (n : ℝ) < 2 * k) (σ : ℝ)
    (U : VelocitySpace n (k+1) (Point n)) (R : W^{k,2}(ℝ^n)) (j : Fin n)
    (f : Lp ℝ ∞ (volume : Measure (Point n))) : Prop :=
  ∀ (i : Fin n) (φ : Test n), testPairing ∞ (iteratedPartialDerivTest [i] φ) f =
    (∑ l : Fin n, nearTestIntegral hk U R l j (weightedPartial σ i l)
        (fun p => -(p.2 • p.1)) φ) + nearTestIntegral hk U R i j (smoothNear σ) (fun _ => 0) φ

include hk0 in
theorem nearForce_exists_of_test {σ : ℝ} (hs : 0 ≤ σ) (hd : σ < n)
    (U : VelocitySpace n (k+1) (Point n)) (R : W^{k,2}(ℝ^n)) (j : Fin n)
    (f : Lp ℝ ∞ (volume : Measure (Point n))) (h : NearGradientIdentity hk σ U R j f) :
    ∃ V : VelocitySpace n (k+1) ℝ, V.val.1 = f ∧
      ∀ a : Fin (k+1) → Fin n, V.val.2 a = nearForceRow hk0 hk σ U R (a 0) j (Fin.tail a) := by
  let G := fun i => nearGradientGraph hk0 hk σ U R i j
  have hi (i : Fin n) (φ : Test n) : testPairing ∞ (iteratedPartialDerivTest [i] φ) f =
      -testPairing ∞ φ (G i).val.1 := by
    change _ = -nearBaseTest k φ (nearGradientGraph hk0 hk σ U R i j)
    rw [nearGradientGraph_test hk0 hk hs hd, h i φ]
    ring
  exact ⟨⟨_, lift_gradient_rows f G hi⟩, rfl, fun a =>
    nearGradientGraph_top hk0 hk hs hd U R (a 0) j (Fin.tail a)⟩

end
end EAS.HomogeneousInterpolation
#print axioms EAS.HomogeneousInterpolation.lift_gradient_rows
#print axioms EAS.HomogeneousInterpolation.nearForce_exists_of_test
