import EASD.FarDerivativeL2
import EASD.NearPhysicalEnergy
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

theorem far_kernel_graph [NeZero n] (hk : (n : ℝ) < 2 * k) (hs : 0 < σ) :
    ∃ K : VelocitySpace n (k+1) ℝ, (K.val.1 : Point n → ℝ) =ᵐ[volume] smoothFar σ ∧
      ∀ a, (K.val.2 a : Point n → ℝ) =ᵐ[volume]
        iteratedPartialDeriv (List.ofFn a) (smoothFar σ) := by
  have hb : MemLp (smoothFar (n := n) σ) ∞ volume :=
    memLp_top_of_bound (far_smooth σ).continuous.aestronglyMeasurable 1
      (Filter.Eventually.of_forall (smoothFar_bound hs.le))
  apply exists_velocitySpace _ hb _ (far_top_L2 hs hk)
  intro a
  apply VectorValued.hasWeakDerivativeOn_real_iff.mpr
  exact hasWeakDerivativeOn_iteratedPartialDeriv (far_smooth σ) (List.ofFn a)

def farGraphConv (K : VelocitySpace n k ℝ) (f : Point n → ℝ) :=
  ∫ y, f y • shiftGraph (-y) K

theorem farGraphConv_integrable [NeZero n] (hk : (n : ℝ) < 2 * k)
    (K : VelocitySpace n k ℝ) {f : Point n → ℝ} (hf : Integrable f) :
    Integrable (fun y => f y • shiftGraph (-y) K) := by
  have hc : Continuous (fun y => shiftGraph (-y) K) :=
    (shiftGraph_continuous hk K).comp continuous_neg
  refine (hf.norm.mul_const ‖K‖).mono' (hf.aestronglyMeasurable.smul hc.aestronglyMeasurable) ?_
  apply Filter.Eventually.of_forall
  intro y
  rw [norm_smul,shiftGraph_norm]

theorem farGraphConv_bound (K : VelocitySpace n k ℝ) (f : Point n → ℝ) :
    ‖farGraphConv K f‖ ≤ (∫ y, |f y|) * ‖K‖ := by
  refine (norm_integral_le_integral_norm _).trans ?_
  simp only [norm_smul, shiftGraph_norm, Real.norm_eq_abs, integral_mul_const, le_refl]

theorem farGraphConv_test [NeZero n] (hk : (n : ℝ) < 2 * k)
    (K : VelocitySpace n k ℝ) (he : (K.val.1 : Point n → ℝ) =ᵐ[volume] smoothFar σ)
    {f : Point n → ℝ} (hf : Integrable f) (φ : Test n) :
    testPairing ∞ φ (farGraphConv K f).val.1 =
      ∫ y, f y * ∫ x, φ x * smoothFar σ (x-y) := by
  change nearBaseTest k φ (farGraphConv K f) = _
  rw [farGraphConv, ← (nearBaseTest k φ).integral_comp_comm (farGraphConv_integrable hk K hf)]
  apply integral_congr_ae
  filter_upwards with y
  rw [map_smul]
  apply congrArg (fun r : ℝ => f y * r)
  change testPairing ∞ φ (shiftGraph (-y) K).val.1 = _
  rw [testPairing_apply]
  have ha : ((shiftGraph (-y) K).val.1 : Point n → ℝ) =ᵐ[volume] fun x => K.val.1 (x + -y) :=
    Lp.coeFn_compMeasurePreserving _ (measurePreserving_add_right volume (-y))
  apply integral_congr_ae
  filter_upwards [ha,(measurePreserving_add_right volume (-y)).quasiMeasurePreserving.ae he] with x hx hy
  rw [hx,hy,sub_eq_add_neg]
  rfl

end
end EAS.HomogeneousInterpolation
#print axioms EAS.HomogeneousInterpolation.far_kernel_graph
#print axioms EAS.HomogeneousInterpolation.farGraphConv_integrable
#print axioms EAS.HomogeneousInterpolation.farGraphConv_bound
#print axioms EAS.HomogeneousInterpolation.farGraphConv_test
