import EASD.HomogeneousProductTame
import EASD.ClosedGraphBilinearLift
import EASD.GraphUniqueness

open MeasureTheory SobolevSpace.Approximation
open scoped ENNReal

namespace EAS.HomogeneousInterpolation
noncomputable section

/-- The original bounded base class, without a change of measure. -/
def homogeneousBaseVolumeCLM {n k : ℕ} : EAS.MixedSobolev.VelocitySpace n k ℝ →L[ℝ]
    Lp ℝ ∞ (volume : Measure (Point n)) :=
  (ContinuousLinearMap.fst ℝ (Lp ℝ ∞ (volume : Measure (Point n)))
    ((Fin k → Fin n) → Lp ℝ 2 (volume : Measure (Point n)))).comp
      (EAS.MixedSobolev.graph n k ℝ).subtypeL

/-- The bounded zero-order bilinear product. -/
def homogeneousLowerProductCLM {n k : ℕ} : EAS.MixedSobolev.VelocitySpace n k ℝ →L[ℝ]
    EAS.MixedSobolev.VelocitySpace n k ℝ →L[ℝ] Lp ℝ ∞ (volume : Measure (Point n)) :=
  ((ContinuousLinearMap.mul ℝ ℝ).holderL volume ∞ ∞ ∞).bilinearComp
    homogeneousBaseVolumeCLM homogeneousBaseVolumeCLM

theorem homogeneousBaseVolumeCLM_injective {n k : ℕ} :
    Function.Injective (homogeneousBaseVolumeCLM (n := n) (k := k)) := by
  intro U V h
  exact EAS.MixedSobolev.velocity_base_injective h

/-- The weak homogeneous product as a continuous bilinear Banach-space map. -/
def homogeneousProductCLM {n k : ℕ} [NeZero n] (hk0 : 0 < k)
    (hk : (n : ℝ) < 2 * k) (μ : Mollifier n) :
    EAS.MixedSobolev.VelocitySpace n k ℝ →L[ℝ]
      EAS.MixedSobolev.VelocitySpace n k ℝ →L[ℝ] EAS.MixedSobolev.VelocitySpace n k ℝ :=
  EAS.MixedSobolev.closedGraphBilinearLift homogeneousLowerProductCLM homogeneousBaseVolumeCLM
    homogeneousBaseVolumeCLM_injective
    (fun U V => ⟨homogeneousProduct hk0 hk μ U V, rfl⟩)

/-- The abstract continuous lift is exactly the explicit Leibniz weak graph. -/
theorem homogeneousProductCLM_eq {n k : ℕ} [NeZero n] (hk0 : 0 < k)
    (hk : (n : ℝ) < 2 * k) (μ : Mollifier n)
    (U V : EAS.MixedSobolev.VelocitySpace n k ℝ) :
    homogeneousProductCLM hk0 hk μ U V = homogeneousProduct hk0 hk μ U V := by
  apply homogeneousBaseVolumeCLM_injective
  have h : homogeneousBaseVolumeCLM (homogeneousProductCLM hk0 hk μ U V) =
      homogeneousLowerProductCLM U V := by
    apply EAS.MixedSobolev.closedGraphBilinearLift_base
  exact h

/-- Quantitative tame derivative estimate for the actual continuous product map. -/
theorem homogeneousProductCLM_top_tame {n k : ℕ} [NeZero n] (hk0 : 0 < k)
    (hk : (n : ℝ) < 2 * k) (μ : Mollifier n) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (U V : EAS.MixedSobolev.VelocitySpace n k ℝ)
      (BU BV : ℝ), 0 ≤ BU → 0 ≤ BV →
      (∀ a : Fin k → Fin n, ‖U.val.2 a‖ ≤ BU) →
      (∀ a : Fin k → Fin n, ‖V.val.2 a‖ ≤ BV) →
      ∀ a : Fin k → Fin n,
      ‖(homogeneousProductCLM hk0 hk μ U V).val.2 a‖ ≤
        C * (‖U.val.1‖ * BV + ‖V.val.1‖ * BU) := by
  obtain ⟨C, hC, hbound⟩ := homogeneousProductAmbient_top_tame (n := n) hk0
  refine ⟨C, hC, fun U V BU BV hBU hBV hU hV a => ?_⟩
  rw [homogeneousProductCLM_eq]
  exact hbound U V BU BV hBU hBV hU hV a

set_option maxHeartbeats 800000 in
/-- The product differences have the bilinear stability bound needed in a
future fixed-point map; existence of that PDE fixed point is not asserted here. -/
theorem homogeneousProductCLM_difference_bound {n k : ℕ} [NeZero n] (hk0 : 0 < k)
    (hk : (n : ℝ) < 2 * k) (μ : Mollifier n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (U V S T : EAS.MixedSobolev.VelocitySpace n k ℝ),
      ‖homogeneousProductCLM hk0 hk μ U V - homogeneousProductCLM hk0 hk μ S T‖ ≤
        C * (‖U - S‖ * ‖V‖ + ‖S‖ * ‖V - T‖) := by
  let : SeminormedAddCommGroup (EAS.MixedSobolev.VelocitySpace n k ℝ →L[ℝ]
      EAS.MixedSobolev.VelocitySpace n k ℝ) := inferInstance
  let : NormedSpace ℝ (EAS.MixedSobolev.VelocitySpace n k ℝ →L[ℝ]
      EAS.MixedSobolev.VelocitySpace n k ℝ) := inferInstance
  let P := homogeneousProductCLM hk0 hk μ
  refine ⟨‖P‖, norm_nonneg P, fun U V S T => ?_⟩
  have he : P U V - P S T = P (U - S) V + P S (V - T) := by
    rw [map_sub, sub_apply, map_sub]
    abel
  rw [he]
  exact (norm_add_le _ _).trans ((add_le_add (P.le_opNorm₂ (U - S) V)
    (P.le_opNorm₂ S (V - T))).trans_eq (by ring))

end
end EAS.HomogeneousInterpolation

#print axioms EAS.HomogeneousInterpolation.homogeneousProductCLM
#print axioms EAS.HomogeneousInterpolation.homogeneousProductCLM_eq
#print axioms EAS.HomogeneousInterpolation.homogeneousProductCLM_top_tame
#print axioms EAS.HomogeneousInterpolation.homogeneousProductCLM_difference_bound
