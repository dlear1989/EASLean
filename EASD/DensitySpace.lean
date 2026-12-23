import EASD.MixedPairing
import PDE.Spaces.Sobolev.Approximation.VectorValued.Mollification.Operator

open MeasureTheory TopologicalSpace Set SobolevSpace.GraphSpace
open scoped ENNReal Sobolev Distributions

namespace EAS.MixedSobolev
noncomputable section

abbrev DensityAmbient (n m : ℕ) := W^{m,2}(ℝ^n; ℝ) × W^{1,1}(ℝ^n; ℝ)

/-- The order-zero Sobolev coordinate, as a bounded linear map. -/
def densityBase {n m : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    W^{m,p}(ℝ^n; ℝ) →L[ℝ] Lp ℝ p (SobolevSpace.domainMeasure n (⊤ : Opens (Point n))) :=
  SobolevSpace.VectorValued.coordinateCLM (baseIndex n m)

/-- Test the equality of the Hm and W11 density representatives. -/
def densityConstraint {n m : ℕ} (φ : Test n) : DensityAmbient n m →L[ℝ] ℝ :=
  (testPairingOn 2 (SobolevSpace.domainMeasure n (⊤ : Opens (Point n))) φ).comp
    ((densityBase 2).comp (ContinuousLinearMap.fst ℝ _ _)) -
  (testPairingOn 1 (SobolevSpace.domainMeasure n (⊤ : Opens (Point n))) φ).comp
    ((densityBase 1).comp (ContinuousLinearMap.snd ℝ _ _))

/-- Hm and W11 descriptions of the same density. -/
def densityGraph (n m : ℕ) : Submodule ℝ (DensityAmbient n m) :=
  ⨅ φ : Test n, (densityConstraint (m := m) φ).ker

theorem mem_densityGraph {n m : ℕ} (U : DensityAmbient n m) :
    U ∈ densityGraph n m ↔ ∀ φ : Test n, densityConstraint φ U = 0 := by
  simp [densityGraph]

/-- The compatible density intersection is closed. -/
theorem densityGraph_closed (n m : ℕ) : IsClosed (densityGraph n m : Set (DensityAmbient n m)) := by
  have heq : (densityGraph n m : Set (DensityAmbient n m)) =
      ⋂ φ : Test n, {U | densityConstraint (m := m) φ U = 0} := by
    ext U
    simp [mem_densityGraph]
  rw [heq]
  exact isClosed_iInter fun φ => isClosed_eq (densityConstraint (m := m) φ).continuous continuous_const

/-- A Banach space realizing the compatible intersection Hm ∩ W11. -/
abbrev DensitySpace (n m : ℕ) := densityGraph n m

instance densitySpace_complete (n m : ℕ) : CompleteSpace (DensitySpace n m) :=
  (densityGraph_closed n m).completeSpace_coe

/-- The compatibility condition identifies the same a.e. density. -/
theorem mem_densityGraph_iff_ae {n m : ℕ} (U : DensityAmbient n m) :
    U ∈ densityGraph n m ↔
      (densityBase 2 U.1 : Point n → ℝ) =ᵐ[SobolevSpace.domainMeasure n (⊤ : Opens (Point n))]
        (densityBase 1 U.2 : Point n → ℝ) := by
  rw [mem_densityGraph]
  constructor
  · intro h
    have hw : SobolevSpace.VectorValued.HasWeakDerivativeOn ⊤ []
        (densityBase 2 U.1) (densityBase 1 U.2) := by
      refine ⟨?_, ?_, ?_⟩
      · exact SobolevSpace.memLp_locallyIntegrableOn_domain (Lp.memLp _) (by norm_num)
      · exact SobolevSpace.memLp_locallyIntegrableOn_domain (Lp.memLp _) (by norm_num)
      · intro φ
        have h0 := h φ
        simp [densityConstraint, testPairingOn_apply, sub_eq_zero] at h0
        simpa [PDE.iteratedPartialDeriv] using h0
    exact (SobolevSpace.VectorValued.hasWeakDerivativeOn_nil hw.locallyIntegrable_f).ae_eq hw
  · intro hae φ
    simp only [densityConstraint, sub_apply, ContinuousLinearMap.comp_apply,
      testPairingOn_apply, sub_eq_zero]
    exact integral_congr_ae (ae_eq_rfl.smul hae)

end
end EAS.MixedSobolev

#print axioms EAS.MixedSobolev.densityGraph_closed
#print axioms EAS.MixedSobolev.mem_densityGraph_iff_ae
#synth CompleteSpace (EAS.MixedSobolev.DensitySpace 3 3)
