import GeneralVector
open MeasureTheory SobolevSpace SobolevSpace.GraphSpace SobolevSpace.Fractional
open scoped ENNReal SchwartzMap Sobolev BesselPotentialSpace
namespace EAS.HomogeneousEmbedding
noncomputable section
variable {n k : ℕ} [NeZero n]

/-- Symmetric multiindices, with no multiplicity for permuted words. -/
abbrev TopIndex (n k : ℕ) := {a : DerivIndex n k // a.1.val = k}

def pureIndex (n k : ℕ) (j : Fin n) : TopIndex n k :=
  ⟨topPureDerivIndex n k j, by simp [topPureDerivIndex,pureDerivIndex,derivIndexOfList]⟩

/-- High pass in the manuscript's two square-sum norms. -/
theorem frequency_energy (k : ℕ)
    (χ : Point n → ℂ) (hs : ContDiff ℝ (⊤ : ℕ∞) χ) (hp : HasCompactSupport χ)
    (hone : ∀ᶠ ξ in nhds (0 : Point n), χ ξ = 1) :
    let S := hp.toSchwartzMap hs
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : Fin n → Lp ℂ ∞ (volume : Measure (Point n)))
      (v : Fin n → TopIndex n k → Lp ℂ 2 (volume : Measure (Point n))),
      (∀ l a, VectorValued.HasWeakDerivativeOn ⊤ (a : TopIndex n k).val.toList (u l) (v l a)) →
      ∃ V : Fin n → ComplexWkSpaceOn n k Set.univ,
        (∀ l, BesselPotentialSpace.toDistr (ofComplexWkSpace (V l)) =
          ((u l - lowCutoffClass S (u l) : Lp ℂ ∞ volume) : 𝓢'(Point n, ℂ))) ∧
        Real.sqrt (∑ l, ∑ a : DerivIndex n k, ‖(V l).val a‖^2) ≤
          C * Real.sqrt (∑ l, ∑ a : TopIndex n k, ‖v l a‖^2) := by
  obtain ⟨B,hB,h⟩ := (vector_frequency_decomposition k χ hs hp hone).1
  refine ⟨Real.sqrt n * (B * n), by positivity, fun u v hv => ?_⟩
  let w := fun j l => v l (pureIndex n k j)
  obtain ⟨V,he,hV⟩ := h u w (fun l j => by
    simpa only [w,pureIndex,topPureDerivIndex_toList] using hv l (pureIndex n k j))
  refine ⟨V,he,?_⟩
  let E := ∑ l, ∑ a, ‖v l a‖^2
  have hw (j : Fin n) : ‖w j‖ ≤ Real.sqrt E := by
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
    intro l
    apply Real.le_sqrt_of_sq_le
    exact (Finset.single_le_sum (f := fun a => ‖v l a‖^2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ (pureIndex n k j))).trans
        (Finset.single_le_sum (f := fun t => ∑ a, ‖v t a‖^2)
          (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ l))
  have hsV : ‖V‖ ≤ B * n * Real.sqrt E := by
    rw [mul_assoc]
    apply hV.trans
    apply mul_le_mul_of_nonneg_left _ hB
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => hw j)
  have heq (l : Fin n) : (∑ a, ‖(V l).val a‖^2) = ‖V l‖^2 :=
    (PiLp.norm_sq_eq_of_L2 _ (V l).val).symm
  simp only [heq]
  calc
    _ ≤ Real.sqrt (∑ _l : Fin n, ‖V‖^2) := Real.sqrt_le_sqrt
      (Finset.sum_le_sum fun l _ => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm V l) 2)
    _ = Real.sqrt n * ‖V‖ := by
      simp [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq (norm_nonneg V)]
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hsV (Real.sqrt_nonneg _)
end
end EAS.HomogeneousEmbedding
#print axioms EAS.HomogeneousEmbedding.frequency_energy
