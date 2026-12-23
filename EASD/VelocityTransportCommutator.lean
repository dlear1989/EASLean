import EASD.DensityFluxW11
import PDE.Spaces.Sobolev.Approximation.Mollification.TransportCommutatorBound

open MeasureTheory SobolevSpace SobolevSpace.GraphSpace SobolevSpace.Approximation Filter
open scoped ENNReal Sobolev Topology

namespace EAS.MixedSobolev
noncomputable section

/-- The actual scalar component of the homogeneous velocity as a W1Infinity coefficient. -/
def velocityComponentW1CLM {n k : ℕ} [NeZero n]
    (hk : (n : ℝ) < 2 * ((k : ℝ) - 1)) (j : Fin n) :
    VelocitySpace n k (Point n) →L[ℝ] W^{1,∞}(ℝ^n) :=
  (SobolevSpace.VectorValued.componentCLM j).comp (velocityW1CLM hk)

theorem velocityComponentW1_base_ae {n k : ℕ} [NeZero n]
    (hk : (n : ℝ) < 2 * ((k : ℝ) - 1)) (U : VelocitySpace n k (Point n)) (j : Fin n) :
    ((velocityComponentW1CLM hk j U).val (baseIndex n 1) : Point n → ℝ) =ᵐ[volume]
      fun x => U.val.1 x j := by
  have h := SobolevSpace.VectorValued.componentCLM_apply_ae j (velocityW1CLM hk U) (baseIndex n 1)
  have h' : ((velocityComponentW1CLM hk j U).val (baseIndex n 1) : Point n → ℝ) =ᵐ[volume]
      fun x => (velocityW1CLM hk U).val (baseIndex n 1) x j := by
    change ((SobolevSpace.VectorValued.componentCLM j (velocityW1CLM hk U)).val
      (baseIndex n 1) : Point n → ℝ) =ᵐ[volume] _
    simpa only [domainMeasure, TopologicalSpace.Opens.coe_top, Measure.restrict_univ] using h
  filter_upwards [h', vectorHomogeneousSobolevCLM_base_ae (r := 1) hk U] with x hx hy
  exact hx.trans (congrArg (fun v : Point n => v j) hy)

/-- A norm estimate with no scale dependence for a W1Infinity transport coefficient. -/
theorem transportCommutator_bound_by_W1 {n : ℕ} (μ : Mollifier n)
    {ε : ℝ} (hε : 0 < ε) (A : W^{1,∞}(ℝ^n)) (j : Fin n) (f : DerivLp n 2 Set.univ) :
    ‖mollifierTransportCommutatorCLM μ hε A j f‖ ≤
      ((n : ℝ) * (∫ x, ‖x‖ * ‖(PDE.partialDeriv j μ.ρ) x‖) + 1) * ‖A‖ * ‖f‖ := by
  have hM : 0 ≤ ∫ x, ‖x‖ * ‖(PDE.partialDeriv j μ.ρ) x‖ :=
    integral_nonneg fun x => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hrow (l : Fin n) : ‖A.val (singleDerivIndex n l)‖ ≤ ‖A‖ :=
    wkpCoordinateCLM_norm_le _ A
  have hsum : (∑ l : Fin n, ‖A.val (singleDerivIndex n l)‖) ≤ (n : ℝ) * ‖A‖ := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
      Finset.sum_le_sum (s := Finset.univ) (fun l _ => hrow l)
  calc
    _ ≤ ((∑ l : Fin n, ‖A.val (singleDerivIndex n l)‖) *
        (∫ x, ‖x‖ * ‖(PDE.partialDeriv j μ.ρ) x‖) + ‖A.val (singleDerivIndex n j)‖) * ‖f‖ :=
      norm_mollifierTransportCommutatorCLM_apply_le μ hε A j f
    _ ≤ (((n : ℝ) * ‖A‖) * (∫ x, ‖x‖ * ‖(PDE.partialDeriv j μ.ρ) x‖) + ‖A‖) * ‖f‖ :=
      mul_le_mul_of_nonneg_right
        (add_le_add (mul_le_mul_of_nonneg_right hsum hM) (hrow j)) (norm_nonneg f)
    _ = _ := by ring

/-- Full spatial transport commutator for the actual homogeneous velocity.
It is u·∇Jε f - Jε(u·∇f), interpreted distributionally for every f∈L². -/
def velocityTransportCommutator {n k : ℕ} [NeZero n] (μ : Mollifier n)
    (hk : (n : ℝ) < 2 * ((k : ℝ) - 1)) {ε : ℝ} (hε : 0 < ε)
    (U : VelocitySpace n k (Point n)) : DerivLp n 2 Set.univ →L[ℝ] DerivLp n 2 Set.univ :=
  ∑ j : Fin n, mollifierTransportCommutatorCLM μ hε (velocityComponentW1CLM hk j U) j

/-- Uniform-in-scale estimate in the original velocity graph norm. -/
theorem velocityTransportCommutator_bound {n k : ℕ} [NeZero n] (μ : Mollifier n)
    (hk : (n : ℝ) < 2 * ((k : ℝ) - 1)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ε : ℝ) (hε : 0 < ε) (U : VelocitySpace n k (Point n))
      (f : DerivLp n 2 Set.univ), ‖velocityTransportCommutator μ hk hε U f‖ ≤ C * ‖U‖ * ‖f‖ := by
  let B (j : Fin n) : ℝ :=
    ((n : ℝ) * (∫ x, ‖x‖ * ‖(PDE.partialDeriv j μ.ρ) x‖) + 1) * ‖velocityComponentW1CLM hk j‖
  have hB (j : Fin n) : 0 ≤ B j := by
    dsimp only [B]
    have hM : 0 ≤ ∫ x, ‖x‖ * ‖(PDE.partialDeriv j μ.ρ) x‖ :=
      integral_nonneg fun x => mul_nonneg (norm_nonneg _) (norm_nonneg _)
    positivity
  refine ⟨∑ j : Fin n, B j, Finset.sum_nonneg (fun j _ => hB j), fun ε hε U f => ?_⟩
  have hterm (j : Fin n) :
      ‖mollifierTransportCommutatorCLM μ hε (velocityComponentW1CLM hk j U) j f‖ ≤ B j * ‖U‖ * ‖f‖ := by
    calc
      _ ≤ ((n : ℝ) * (∫ x, ‖x‖ * ‖(PDE.partialDeriv j μ.ρ) x‖) + 1) *
          ‖velocityComponentW1CLM hk j U‖ * ‖f‖ := transportCommutator_bound_by_W1 μ hε _ j f
      _ ≤ ((n : ℝ) * (∫ x, ‖x‖ * ‖(PDE.partialDeriv j μ.ρ) x‖) + 1) *
          (‖velocityComponentW1CLM hk j‖ * ‖U‖) * ‖f‖ := by
        gcongr
        exact (velocityComponentW1CLM hk j).le_opNorm U
      _ = _ := by dsimp only [B]; ring
  simp only [velocityTransportCommutator, sum_apply]
  calc
    _ ≤ ∑ j : Fin n, ‖mollifierTransportCommutatorCLM μ hε (velocityComponentW1CLM hk j U) j f‖ :=
      norm_sum_le _ _
    _ ≤ ∑ j : Fin n, B j * ‖U‖ * ‖f‖ := Finset.sum_le_sum (fun j _ => hterm j)
    _ = _ := by simp only [Finset.sum_mul]

/-- Strong cancellation of the transport commutator for every L² datum, without
assuming that the datum itself has a weak derivative. -/
theorem velocityTransportCommutator_tendsto {n k : ℕ} [NeZero n] (μ : Mollifier n)
    (hk : (n : ℝ) < 2 * ((k : ℝ) - 1)) (U : VelocitySpace n k (Point n))
    (f : DerivLp n 2 Set.univ) (ε : ℕ → ℝ) (hε : ∀ i, 0 < ε i)
    (hε0 : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun i => velocityTransportCommutator μ hk (hε i) U f) atTop (𝓝 0) := by
  simpa only [velocityTransportCommutator, sum_apply, Finset.sum_const_zero] using
    tendsto_finsetSum Finset.univ (fun j _ =>
      tendsto_mollifierTransportCommutatorCLM μ ε hε hε0 (velocityComponentW1CLM hk j U) j f)


/-- Totalized scale map; positive scales retain the actual commutator. -/
def velocityTransportCommutatorReal {n k : ℕ} [NeZero n] (μ : Mollifier n)
    (hk : (n : ℝ) < 2 * ((k : ℝ) - 1)) (ε : ℝ) (U : VelocitySpace n k (Point n)) :
    DerivLp n 2 Set.univ →L[ℝ] DerivLp n 2 Set.univ :=
  if hε : 0 < ε then velocityTransportCommutator μ hk hε U else 0

/-- Strong cancellation along all positive real scales, as used in the
mollification argument for temporal continuity of transported L² quantities. -/
theorem velocityTransportCommutator_tendsto_real {n k : ℕ} [NeZero n] (μ : Mollifier n)
    (hk : (n : ℝ) < 2 * ((k : ℝ) - 1)) (U : VelocitySpace n k (Point n))
    (f : DerivLp n 2 Set.univ) :
    Tendsto (fun ε => velocityTransportCommutatorReal μ hk ε U f)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
  apply tendsto_positive_of_sequences
  intro ε hε hε0
  apply (velocityTransportCommutator_tendsto μ hk U f ε hε hε0).congr'
  exact Eventually.of_forall fun i => by simp only [velocityTransportCommutatorReal, dite_eq_left (hε i)]

end
end EAS.MixedSobolev

#print axioms EAS.MixedSobolev.velocityTransportCommutator_bound
#print axioms EAS.MixedSobolev.velocityTransportCommutator_tendsto

#print axioms EAS.MixedSobolev.velocityTransportCommutator_tendsto_real
