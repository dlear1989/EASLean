import EASD.MildCoefficients
import EASD.NearRepresentatives
open SobolevSpace.Approximation Filter
open PDE HeatEquation.WholeSpace
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace EAS.MixedSobolev EAS.DataApproximation
open EAS.HomogeneousEmbedding EAS.HomogeneousInterpolation EAS.UniformTime
local notation "Pt" => EAS.MixedSobolev.Point
open scoped ENNReal Sobolev Topology
namespace EAS.Mild
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1100000
variable {n k m : ℕ} {t : ℝ}






open scoped Gradient Laplacian


variable [NeZero n] {T ε σ : ℝ} (hT : 0 ≤ T) (hk : (n : ℝ) < 2 * k)
    (u : Path (StateSpace n (k+1)) T)



variable (hm : (n : ℝ) < 2 * m)

def coefficientSize (hk : (n : ℝ) < 2 * k) (Z : StateSpace n (k+1)) :=
  weakJacobianSize (orderBound hk) Z.2 + densityGradientSize hk (densityHGraphCLM Z.1) +
  ‖densityBoundedClass (orderBound hk) (densityHGraphCLM Z.1)‖ +
  ‖massClass Z.1‖ + ‖massClass Z.1‖ * ‖Z.2.val.1‖ + ‖Z.2.val.1‖ + ‖Z.1.val.2‖

theorem coefficients_same {Z : StateSpace n (k+1)} {W : StateSpace n (m+1)}
    (h : observe n (k+1) Z = observe n (m+1) W) :
    coefficientSize hk Z = coefficientSize hm W := by
  have hr : massClass Z.1 = massClass W.1 := congrArg Prod.fst h
  have hv : Z.2.val.1 = W.2.val.1 := congrArg Prod.snd h
  have hj := jacobian_same (orderBound hk) (orderBound hm) hv
  have hg := density_gradient_same hk hm hr
  have hb := congrArg norm (bounded_same (orderBound hk) (orderBound hm) hr)
  have ha := congrArg norm hr
  have hu := congrArg norm hv
  have hw := congrArg norm (w11_same hr)
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·)
    (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) hj hg) hb) ha)
    (congrArg₂ (· * ·) ha hu)) hu) hw

theorem coefficient_continuous : Continuous (coefficientSize hk) := by
  have hu : Continuous (fun z : StateSpace n (k+1) => z.2) := continuous_snd
  have hd : Continuous (fun z : StateSpace n (k+1) => densityHGraphCLM z.1) :=
    densityHGraphCLM.continuous.comp continuous_fst
  have hr : Continuous (fun z : StateSpace n (k+1) => massClass z.1) :=
    massMap.continuous.comp continuous_fst
  have hv : Continuous (fun z : StateSpace n (k+1) => z.2.val.1) :=
    baseMap.continuous.comp continuous_snd
  have hw : Continuous (fun z : StateSpace n (k+1) => z.1.val.2) :=
    densityW11CLM.continuous.comp continuous_fst
  unfold coefficientSize
  simp only [densityBoundedClass_eq_operator]
  exact (((((((weakJacobianSize_continuous (orderBound hk)).comp hu).add
    ((densityGradientSize_continuous hk).comp hd)).add
    (((sobolevBoundedBaseCLM (orderBound hk)).continuous.comp hd).norm)).add hr.norm).add
    (hr.norm.mul hv.norm)).add hv.norm).add hw.norm

theorem coefficient_bound (u : Path (StateSpace n (k+1)) T) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ t, coefficientSize hk (u t) ≤ L := by
  let f : Path ℝ T := ⟨_,(coefficient_continuous hk).comp u.continuous⟩
  exact ⟨‖f‖,norm_nonneg _,fun t => (le_abs_self (f t)).trans (f.norm_coe_le_norm t)⟩

end
end EAS.Mild
#print axioms EAS.Mild.coefficientSize
#print axioms EAS.Mild.coefficients_same
#print axioms EAS.Mild.coefficient_continuous
#print axioms EAS.Mild.coefficient_bound