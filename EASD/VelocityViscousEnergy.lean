import EASD.VelocityRowSource

open MeasureTheory SobolevSpace SobolevSpace.GraphSpace EAS.MixedSobolev EAS.DataApproximation
open EAS.HomogeneousInterpolation
open scoped ENNReal Sobolev InnerProductSpace

namespace EAS.HomogeneousEmbedding
noncomputable section

variable {n k : ℕ} [NeZero n] (hk0 : 0 < k) (hk : (n : ℝ) < 2 * k)

abbrev VField (n k : ℕ) := VelocitySpace n (k+1) (Point n)

def velocitySlice (U : ℝ → VField n k) (p : VelocityIndex n k) (s : ℝ) :=
  velocityRow p.2 ((U s).val.2 p.1)

/-- The differentiated component equations in L2. F is the applied force.
Only the top derivatives need H2 regularity, never u in L2. -/
def ViscousVelocityRows (U : ℝ → VField n k) (F : VField n k) (t ε : ℝ) : Prop :=
  ∃ (W : VelocityIndex n k → W^{2,2}(ℝ^n)) (V : VelocityIndex n k → DerivLp n 2 Set.univ),
    (∀ p, HasDerivAt (velocitySlice U p) (V p) t) ∧
    (∀ p, velocitySlice U p t = wkpBaseCoordinateCLM (lowerOrderCLM (by norm_num : 1 ≤ 2) (W p))) ∧
    ∀ p, V p = -(∑ j : Fin n, (densityVelocityCoefficients hk (U t) j).val (baseIndex n 1) •
      (lowerOrderCLM (by norm_num : 1 ≤ 2) (W p)).val (singleDerivIndex n j)) +
        ε • wkpLaplacianCLM (W p) + velocityRowSource hk0 hk (U t) F p

def velocityForceFactor (n k : ℕ) : ℝ := n * (Fintype.card (Fin (k+1) → Fin n) : ℝ)

set_option maxHeartbeats 800000 in
theorem viscous_velocity_energy :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (U : ℝ → VField n k) (F : VField n k) (t ε : ℝ), 0 ≤ ε →
      ViscousVelocityRows hk0 hk U F t ε →
      DifferentiableAt ℝ (fun s => topWordEnergy (U s) ^ 2) t ∧
      deriv (fun s => topWordEnergy (U s) ^ 2) t ≤
        2 * (C * weakJacobianSize hk (U t)) * topWordEnergy (U t) ^ 2 +
        2 * (velocityForceFactor n k * topWordEnergy F) * topWordEnergy (U t) := by
  obtain ⟨K,hK,hb⟩ := velocity_source_work hk0 hk
  refine ⟨K + 1/2, by positivity, fun U F t ε hε h => ?_⟩
  obtain ⟨W,V,hd,hbase,heq⟩ := h
  have he : (fun s => ∑ p, ‖velocitySlice U p s‖ ^ 2) =
      fun s => topWordEnergy (U s) ^ 2 := funext fun s => velocityRows_energy (U s)
  constructor
  · rw [← he]
    exact (HasDerivAt.fun_sum (u := Finset.univ) (fun p _ => (hd p).norm_sq)).differentiableAt
  have hr := density_rows_temporal_energy_le (densityVelocityCoefficients hk (U t))
    W (velocitySlice U) V (velocityRowSource hk0 hk (U t) F) t ε hε hd hbase heq
  rw [he, show (∑ p, ‖velocitySlice U p t‖ ^ 2) = topWordEnergy (U t) ^ 2
    from congrFun he t] at hr
  apply hr.trans
  have hdiv := mul_le_mul_of_nonneg_right (densityVelocityCoefficients_div_bound hk (U t))
    (sq_nonneg (topWordEnergy (U t)))
  apply (add_le_add hdiv (mul_le_mul_of_nonneg_left (hb (U t) F) (by norm_num : (0:ℝ) ≤ 2))).trans
  unfold velocityForceFactor
  exact le_of_eq (by ring)

end
end EAS.HomogeneousEmbedding
#print axioms EAS.HomogeneousEmbedding.viscous_velocity_energy
