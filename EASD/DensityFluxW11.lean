import EASD.VectorHomogeneousInclusion
import EASD.StateSpace
import PDE.Spaces.Sobolev.Calculus.Product.VectorValued.Bilinear

open MeasureTheory SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal Sobolev

namespace EAS.MixedSobolev
noncomputable section

/-- The actual density component in W11, as a bounded projection. -/
def densityW11CLM {n m : ℕ} : DensitySpace n m →L[ℝ] W^{1,1}(ℝ^n; ℝ) :=
  (ContinuousLinearMap.snd ℝ _ _).comp (densityGraph n m).subtypeL

/-- The homogeneous velocity inclusion needed for first-order flux products. -/
def velocityW1CLM {n k : ℕ} [NeZero n] (hk : (n : ℝ) < 2 * ((k : ℝ) - 1)) :
    VelocitySpace n k (Point n) →L[ℝ] W^{1,∞}(ℝ^n; Point n) :=
  vectorHomogeneousSobolevCLM (r := 1) hk

/-- Density flux in W11 with its real weak Leibniz derivatives. The velocity
is only bounded at order zero; no L² norm of the velocity is used. -/
def densityFluxCLM {n m k : ℕ} [NeZero n] (hk : (n : ℝ) < 2 * ((k : ℝ) - 1)) :
    DensitySpace n m →L[ℝ] VelocitySpace n k (Point n) →L[ℝ] W^{1,1}(ℝ^n; Point n) :=
  (SobolevSpace.VectorValued.bilinearCLM (p := 1) (q := ∞) (r := 1)
    (ContinuousLinearMap.lsmul ℝ ℝ)).bilinearComp densityW11CLM (velocityW1CLM hk)

/-- The constructed flux is the pointwise density times the original velocity a.e. -/
theorem densityFlux_base_ae {n m k : ℕ} [NeZero n]
    (hk : (n : ℝ) < 2 * ((k : ℝ) - 1)) (R : DensitySpace n m)
    (U : VelocitySpace n k (Point n)) :
    ((densityFluxCLM hk R U).val (baseIndex n 1) : Point n → Point n) =ᵐ[volume]
      fun x => densityBase 1 R.val.2 x • U.val.1 x := by
  have hflux := SobolevSpace.VectorValued.bilinearCLM_base_ae
    (n := n) (Ω := ⊤) (p := 1) (q := ∞) (r := 1)
    (ContinuousLinearMap.lsmul ℝ ℝ) R.val.2 (velocityW1CLM hk U)
  have hf : ((densityFluxCLM hk R U).val (baseIndex n 1) : Point n → Point n) =ᵐ[volume]
      fun x => R.val.2.val (baseIndex n 1) x • (velocityW1CLM hk U).val (baseIndex n 1) x := by
    change ((SobolevSpace.VectorValued.bilinearCLM (p := 1) (q := ∞) (r := 1)
      (ContinuousLinearMap.lsmul ℝ ℝ) R.val.2 (velocityW1CLM hk U)).val (baseIndex n 1) :
      Point n → Point n) =ᵐ[volume] _
    simpa only [domainMeasure, TopologicalSpace.Opens.coe_top, Measure.restrict_univ,
      ContinuousLinearMap.lsmul_apply] using hflux
  filter_upwards [hf, vectorHomogeneousSobolevCLM_base_ae (r := 1) hk U] with x hx hu
  exact hx.trans (congrArg (fun v => densityBase 1 R.val.2 x • v) hu)

/-- The W11 density-flux estimate from the manuscript, with the homogeneous
velocity graph norm controlling its W1Infinity inclusion. -/
theorem densityFlux_W11_bound {n m k : ℕ} [NeZero n]
    (hk : (n : ℝ) < 2 * ((k : ℝ) - 1)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (R : DensitySpace n m) (U : VelocitySpace n k (Point n)),
      ‖densityFluxCLM hk R U‖ ≤ C * ‖R.val.2‖ * ‖U‖ := by
  let : SeminormedAddCommGroup (W^{1,∞}(ℝ^n; Point n) →L[ℝ] W^{1,1}(ℝ^n; Point n)) := inferInstance
  let : NormedSpace ℝ (W^{1,∞}(ℝ^n; Point n) →L[ℝ] W^{1,1}(ℝ^n; Point n)) := inferInstance
  let B : W^{1,1}(ℝ^n; ℝ) →L[ℝ] W^{1,∞}(ℝ^n; Point n) →L[ℝ] W^{1,1}(ℝ^n; Point n) :=
    SobolevSpace.VectorValued.bilinearCLM (ContinuousLinearMap.lsmul ℝ ℝ)
  refine ⟨‖B‖ * ‖velocityW1CLM hk‖, mul_nonneg (norm_nonneg B) (norm_nonneg (velocityW1CLM hk)), fun R U => ?_⟩
  calc
    _ ≤ ‖B‖ * ‖R.val.2‖ * ‖velocityW1CLM hk U‖ := B.le_opNorm₂ _ _
    _ ≤ ‖B‖ * ‖R.val.2‖ * (‖velocityW1CLM hk‖ * ‖U‖) := by
      gcongr
      exact (velocityW1CLM hk).le_opNorm U
    _ = _ := by ring

set_option maxHeartbeats 800000 in
/-- Difference estimate for the actual flux map, suitable for contraction
arguments. Both terms retain the original homogeneous velocity norm. -/
theorem densityFlux_difference_bound {n m k : ℕ} [NeZero n]
    (hk : (n : ℝ) < 2 * ((k : ℝ) - 1)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (R S : DensitySpace n m) (U V : VelocitySpace n k (Point n)),
      ‖densityFluxCLM hk R U - densityFluxCLM hk S V‖ ≤
        C * (‖R - S‖ * ‖U‖ + ‖S‖ * ‖U - V‖) := by
  obtain ⟨C, hC, hbound⟩ := densityFlux_W11_bound (n := n) (m := m) (k := k) hk
  refine ⟨C, hC, fun R S U V => ?_⟩
  let P := densityFluxCLM (m := m) hk
  have hid : P R U - P S V = P (R - S) U + P S (U - V) := by
    simp only [map_sub, sub_apply]
    abel
  change ‖P R U - P S V‖ ≤ C * (‖R - S‖ * ‖U‖ + ‖S‖ * ‖U - V‖)
  calc
    _ = ‖P (R - S) U + P S (U - V)‖ := congrArg norm hid
    _ ≤ ‖P (R - S) U‖ + ‖P S (U - V)‖ := norm_add_le _ _
    _ ≤ C * ‖(R - S).val.2‖ * ‖U‖ + C * ‖S.val.2‖ * ‖U - V‖ :=
      add_le_add (hbound (R - S) U) (hbound S (U - V))
    _ ≤ C * ‖R - S‖ * ‖U‖ + C * ‖S‖ * ‖U - V‖ := by
      gcongr
      · exact norm_snd_le (R - S).val
      · exact norm_snd_le S.val
    _ = _ := by ring

end
end EAS.MixedSobolev

#print axioms EAS.MixedSobolev.densityFlux_base_ae
#print axioms EAS.MixedSobolev.densityFlux_W11_bound
#print axioms EAS.MixedSobolev.densityFlux_difference_bound
