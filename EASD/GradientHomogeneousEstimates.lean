import EASD.ShiftedHomogeneousGraph
import EASD.HomogeneousInterpolationEndpoints

open MeasureTheory SobolevSpace SobolevSpace.GagliardoNirenberg
open scoped ENNReal

namespace EAS.HomogeneousInterpolation
noncomputable section

/-- Interpolation based at a bounded first derivative. Its lower endpoint is
that gradient component, and its upper endpoint is the original order-(k+1)
derivative bound. This is the shifted estimate used for transport. -/
theorem gradient_homogeneous_GN {n : ℕ} [NeZero n] {k : ℕ} (hk : 0 < k) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (U : EAS.MixedSobolev.VelocitySpace n (k + 1) ℝ)
      (i : Fin n) (g : Lp ℝ ∞ (volume : Measure (Point n))),
      HasWeakDerivativeOn Set.univ [i] U.val.1 g →
      ∀ B : ℝ, 0 ≤ B → (∀ a : Fin (k + 1) → Fin n, ‖U.val.2 a‖ ≤ B) →
      ∀ (α : List (Fin n)), α.length ≤ k → ∀ d : Point n → ℝ,
      HasWeakDerivativeOn Set.univ α g d →
        MemLp d (derivativeExponent k α.length) volume ∧
        lpNorm d (derivativeExponent k α.length) volume ≤
          C * ‖g‖ ^ (1 - (α.length : ℝ) / k) * B ^ ((α.length : ℝ) / k) := by
  obtain ⟨C, hC, hGN⟩ := homogeneous_GN_all_orders (n := n) hk
  refine ⟨C, hC, fun U i g hg B hB htop α hα d hd => ?_⟩
  obtain ⟨V, hVbase, hVtop⟩ := EAS.MixedSobolev.exists_shifted_homogeneous_graph U i g hg
  have ht (a : Fin k → Fin n) : ‖V.val.2 a‖ ≤ B := by rw [hVtop]; exact htop _
  have hdV : HasWeakDerivativeOn Set.univ α V.val.1 d := by rw [hVbase]; exact hd
  simpa only [hVbase] using hGN V B hB ht α hα d hdV

/-- Every complementary product of derivatives of two bounded gradient
components has the tame bound required by the high-order transport expansion.
The two endpoint terms are included. -/
theorem gradient_homogeneous_product {n : ℕ} [NeZero n] {k : ℕ} (hk : 0 < k) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (U V : EAS.MixedSobolev.VelocitySpace n (k + 1) ℝ)
      (i j : Fin n) (gU gV : Lp ℝ ∞ (volume : Measure (Point n))),
      HasWeakDerivativeOn Set.univ [i] U.val.1 gU →
      HasWeakDerivativeOn Set.univ [j] V.val.1 gV →
      ∀ BU BV : ℝ, 0 ≤ BU → 0 ≤ BV →
      (∀ a : Fin (k + 1) → Fin n, ‖U.val.2 a‖ ≤ BU) →
      (∀ a : Fin (k + 1) → Fin n, ‖V.val.2 a‖ ≤ BV) →
      ∀ (α β : List (Fin n)), α.length + β.length = k →
      ∀ (f g : Point n → ℝ),
      HasWeakDerivativeOn Set.univ α gU f → HasWeakDerivativeOn Set.univ β gV g →
        MemLp (fun x => f x * g x) 2 volume ∧
        lpNorm (fun x => f x * g x) 2 volume ≤ C * (‖gU‖ * BV + ‖gV‖ * BU) := by
  obtain ⟨C, hC, hprod⟩ := homogeneous_leibniz_term (n := n) hk
  refine ⟨C, hC, fun U V i j gU gV hgU hgV BU BV hBU hBV hU hV α β hsum f g hf hg => ?_⟩
  obtain ⟨S, hSb, hSt⟩ := EAS.MixedSobolev.exists_shifted_homogeneous_graph U i gU hgU
  obtain ⟨T, hTb, hTt⟩ := EAS.MixedSobolev.exists_shifted_homogeneous_graph V j gV hgV
  have hS (a : Fin k → Fin n) : ‖S.val.2 a‖ ≤ BU := by rw [hSt]; exact hU _
  have hT (a : Fin k → Fin n) : ‖T.val.2 a‖ ≤ BV := by rw [hTt]; exact hV _
  have hfS : HasWeakDerivativeOn Set.univ α S.val.1 f := by rw [hSb]; exact hf
  have hgT : HasWeakDerivativeOn Set.univ β T.val.1 g := by rw [hTb]; exact hg
  simpa only [hSb, hTb] using hprod S T BU BV hBU hBV hS hT α β hsum f g hfS hgT

end
end EAS.HomogeneousInterpolation

#print axioms EAS.HomogeneousInterpolation.gradient_homogeneous_GN
#print axioms EAS.HomogeneousInterpolation.gradient_homogeneous_product
