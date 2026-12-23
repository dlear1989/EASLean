import EASD.NearPhysicalTest
import EASD.HomogeneousRegularityBridge
import PDE.Spaces.Sobolev.Calculus.Differentiation.ClassicalToWeak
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

theorem continuous_class_bound {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (f : Lp F ∞ (volume : Measure (Point n))) {g : Point n → F}
    (hc : Continuous g) (he : (f : Point n → F) =ᵐ[volume] g) (x : Point n) : ‖g x‖ ≤ ‖f‖ := by
  have ha : (fun y => max ‖g y‖ ‖f‖) =ᵐ[volume] fun _ => ‖f‖ := by
    filter_upwards [base_ae_bound f, he] with y hy h
    exact max_eq_right (h ▸ hy)
  exact max_eq_right_iff.mp (congrFun (Measure.eq_of_ae_eq ha
    (hc.norm.max continuous_const) continuous_const) x)

theorem compact_scalar_bound {g : Point n → ℝ} (hc : Continuous g) (hp : HasCompactSupport g) :
    ∃ B : ℝ, ∀ x, ‖g x‖ ≤ B := by
  obtain ⟨B,hB⟩ := (show IsCompact (tsupport g) from hp).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨|B|,fun x => ?_⟩
  by_cases h : x ∈ tsupport g
  · exact (hB x h).trans (le_abs_self _)
  rw [image_eq_zero_of_notMem_tsupport h, norm_zero]
  exact abs_nonneg _

theorem near_axis_ae [NeZero n] (hk : (n : ℝ) < 2 * k)
    (V : VelocitySpace n (k+1) ℝ) {u : Point n → ℝ} (hu : ContDiff ℝ 1 u)
    (he : (V.val.1 : Point n → ℝ) =ᵐ[volume] u) (l : Fin n) :
    (homogeneousGradientBaseCLM hk l V : Point n → ℝ) =ᵐ[volume] axisD u l := by
  have hw := homogeneousGradientBaseCLM_weak hk l V
  have ht := hasWeakDerivativeOn_of_contDiffAt_one isOpen_univ
    (f := u) (fun _ _ => hu.contDiffAt) l
  have hb : (V.val.1 : Point n → ℝ) =ᵐ[domainMeasure n Set.univ] u := by
    simpa only [domainMeasure, Measure.restrict_univ] using he
  change _ =ᵐ[volume] PDE.partialDeriv l u
  simpa only [domainMeasure, Measure.restrict_univ] using
    (hw.congr_ae hb Filter.EventuallyEq.rfl).unique_ae isOpen_univ ht

theorem shiftedPair_eq_test [NeZero n] (hk : (n : ℝ) < 2 * k)
    (U : VelocitySpace n (k+1) (Point n)) (R : W^{k,2}(ℝ^n)) (i j : Fin n)
    {ρ u : Point n → ℝ} (hr : baseRepresentative R =ᵐ[volume] ρ)
    (hu : ContDiff ℝ 1 u) (he : ((mapHomogeneous (EuclideanSpace.proj j) U).val.1 :
      Point n → ℝ) =ᵐ[volume] u) (w : Point n → ℝ) (d : Point n × ℝ → Point n) (φ : Test n) :
    shiftedPair ρ w φ (axisD u i) d = nearTestIntegral hk U R i j w d φ := by
  have ha := near_axis_ae hk _ hu he i
  apply integral_congr_ae
  filter_upwards with p
  apply congrArg (fun r : ℝ => w p.1 * r)
  apply integral_congr_ae
  filter_upwards [(measurePreserving_add_right volume (d p)).quasiMeasurePreserving.ae ha,
    (measurePreserving_add_right volume (-p.1)).quasiMeasurePreserving.ae hr] with x hx hy
  simp only [smul_eq_mul, hx, hy]

end
end EAS.HomogeneousInterpolation
#print axioms EAS.HomogeneousInterpolation.continuous_class_bound
#print axioms EAS.HomogeneousInterpolation.compact_scalar_bound
#print axioms EAS.HomogeneousInterpolation.near_axis_ae
#print axioms EAS.HomogeneousInterpolation.shiftedPair_eq_test
