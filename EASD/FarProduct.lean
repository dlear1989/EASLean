import EASD.FarConvolutionClass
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
variable [NeZero n] (hk0 : 0 < k) (hk : (n : ℝ) < 2 * k)

def farEntry (K V : VelocitySpace n k ℝ) (ρ u : Point n → ℝ) :=
  farGraphConv K (fun y => ρ y * u y) -
    homogeneousProductCLM hk0 hk (standardMollifier n) V (farGraphConv K ρ)

omit [NeZero n] in
theorem graph_base_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (V : VelocitySpace n k F) : ‖V.val.1‖ ≤ ‖V‖ := le_max_left _ _

omit [NeZero n] in
theorem graph_word_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (V : VelocitySpace n k F) (a : Fin k → Fin n) : ‖V.val.2 a‖ ≤ ‖V‖ :=
  (norm_le_pi_norm V.val.2 a).trans (le_max_right _ _)

omit [NeZero n] in
theorem scalar_mass_bound {ρ u : Point n → ℝ} (hi : Integrable ρ) (hc : Continuous u)
    {A : ℝ} (hb : ∀ y, ‖u y‖ ≤ A) :
    Integrable (fun y => ρ y * u y) ∧ (∫ y, |ρ y * u y|) ≤ (∫ y, |ρ y|) * A := by
  have hm := hi.mul_bdd hc.aestronglyMeasurable (Filter.Eventually.of_forall hb)
  refine ⟨hm,?_⟩
  rw [← integral_mul_const]
  apply integral_mono hm.abs (hi.abs.mul_const A)
  intro x
  simp only [abs_mul]
  exact mul_le_mul_of_nonneg_left (hb x) (abs_nonneg _)

set_option maxHeartbeats 600000 in
theorem farEntry_bound (K : VelocitySpace n k ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (V : VelocitySpace n k ℝ) (ρ u : Point n → ℝ),
      Integrable ρ → Continuous u → (V.val.1 : Point n → ℝ) =ᵐ[volume] u →
      ‖farEntry hk0 hk K V ρ u‖ ≤ C * (∫ y, |ρ y|) * ‖V‖ := by
  let : SeminormedAddCommGroup (VelocitySpace n k ℝ →L[ℝ] VelocitySpace n k ℝ) := inferInstance
  let : NormedSpace ℝ (VelocitySpace n k ℝ →L[ℝ] VelocitySpace n k ℝ) := inferInstance
  let P := homogeneousProductCLM hk0 hk (standardMollifier n)
  refine ⟨(1+‖P‖)*‖K‖,by positivity,fun V ρ u hi hc he => ?_⟩
  have hb (x : Point n) := (continuous_class_bound _ hc he x).trans (graph_base_le V)
  have hh := (scalar_mass_bound hi hc hb).2
  have h1 := (farGraphConv_bound K (fun y => ρ y * u y)).trans
    (mul_le_mul_of_nonneg_right hh (norm_nonneg _))
  have h2 := (P.le_opNorm₂ V (farGraphConv K ρ)).trans
    (mul_le_mul_of_nonneg_left (farGraphConv_bound K ρ) (by positivity))
  exact (norm_sub_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

theorem farEntry_ae (hs : 0 < σ) (K V : VelocitySpace n k ℝ)
    (hK : (K.val.1 : Point n → ℝ) =ᵐ[volume] smoothFar σ)
    (ρ u : Point n → ℝ) (hi : Integrable ρ) (hm : Measurable ρ) (hc : Continuous u)
    (he : (V.val.1 : Point n → ℝ) =ᵐ[volume] u) :
    ((farEntry hk0 hk K V ρ u).val.1 : Point n → ℝ) =ᵐ[volume]
      fun x => farScalarConv σ (fun y => ρ y * u y) x - u x * farScalarConv σ ρ x := by
  let P := homogeneousProductCLM hk0 hk (standardMollifier n) V (farGraphConv K ρ)
  let A := farGraphConv K (fun y => ρ y * u y)
  have hP : (P.val.1 : Point n → ℝ) =ᵐ[volume] fun x => V.val.1 x * (farGraphConv K ρ).val.1 x := by
    unfold P
    rw [homogeneousProductCLM_eq]
    exact homogeneousProductAmbient_base_ae hk0 _ _
  have hu := (scalar_mass_bound hi hc (continuous_class_bound _ hc he)).1
  have hA := farGraphConv_ae hk hs K hK hu (hm.mul hc.measurable)
  apply (Lp.coeFn_sub A.val.1 P.val.1).trans
  filter_upwards [hP,hA,he,farGraphConv_ae hk hs K hK hi hm] with x hp ha hx hr
  rw [Pi.sub_apply,hp,hx,hr]
  exact congrArg (fun r : ℝ => r - u x * farScalarConv σ ρ x) ha

end
end EAS.HomogeneousInterpolation
#print axioms EAS.HomogeneousInterpolation.graph_base_le
#print axioms EAS.HomogeneousInterpolation.graph_word_le
#print axioms EAS.HomogeneousInterpolation.scalar_mass_bound
#print axioms EAS.HomogeneousInterpolation.farEntry_bound
#print axioms EAS.HomogeneousInterpolation.farEntry_ae
