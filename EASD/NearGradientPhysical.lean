import EASD.NearRepresentatives
open MeasureTheory Metric Set SobolevSpace.Approximation PDE
open scoped Topology
namespace EAS.HomogeneousInterpolation
noncomputable section
variable {n : ℕ} {σ : ℝ}
open EAS.MixedSobolev
open scoped ENNReal
open SobolevSpace SobolevSpace.GraphSpace
open scoped Sobolev
variable {k : ℕ}

set_option maxHeartbeats 800000 in
theorem near_gradient_physical [NeZero n] (hk : (n : ℝ) < 2 * k)
    (hs : 0 < σ) (hd : σ < n)
    (U : VelocitySpace n (k+1) (Point n)) (R : W^{k,2}(ℝ^n)) (j : Fin n)
    {ρ u : Point n → ℝ} (hr : baseRepresentative R =ᵐ[volume] ρ)
    (hi : Integrable ρ) (hu : ContDiff ℝ 1 u)
    (he : ((mapHomogeneous (EuclideanSpace.proj j) U).val.1 : Point n → ℝ) =ᵐ[volume] u)
    (f : Lp ℝ ∞ (volume : Measure (Point n)))
    (hf : (f : Point n → ℝ) =ᵐ[volume] nearScalar σ ρ u) :
    NearGradientIdentity hk σ U R j f := by
  intro i φ
  let V := mapHomogeneous (EuclideanSpace.proj j) U
  have hb (l : Fin n) (x : Point n) : ‖axisD u l x‖ ≤ weakJacobianSize hk U :=
    (continuous_class_bound _ (axisD_cont hu l) (near_axis_ae hk V hu he l) x).trans
      (weakJacobianSize_coordinate hk U l j)
  have hc : ContDiff ℝ 1 φ.toFun := φ.contDiff.of_le (by simp)
  have hp : HasCompactSupport (axisD φ.toFun i) :=
    (VectorValued.iteratedPartialDerivTest [i] φ).hasCompactSupport
  obtain ⟨A,ha⟩ := compact_scalar_bound hc.continuous φ.hasCompactSupport
  obtain ⟨D,hD⟩ := compact_scalar_bound (axisD_cont hc i) hp
  have ht := physical_near_test hs hd hi hc φ.hasCompactSupport hu ha hb
    (continuous_class_bound _ hu.continuous he) i hD
  have hh (l : Fin n) (w : Point n → ℝ) (d : Point n × ℝ → Point n) :=
    shiftedPair_eq_test hk U R l j hr hu he w d φ
  rw [testPairing_apply]
  apply Eq.trans _ (ht.trans ?_)
  · apply integral_congr_ae
    filter_upwards [hf] with x hx
    rw [hx]
    rfl
  · exact congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun l _ => hh l (weightedPartial σ i l) alongSegment)
      (hh i (smoothNear σ) (fun _ => 0))

end
end EAS.HomogeneousInterpolation
#print axioms EAS.HomogeneousInterpolation.near_gradient_physical
