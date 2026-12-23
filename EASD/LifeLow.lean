import EASD.LifeCombined
import EASD.MildDerivativePath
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
open scoped Convolution

open scoped NNReal
variable {T : ℝ}

variable [NeZero n] {σ S L : ℝ} {Z : StateSpace n (k+1)}
    (hk : (n : ℝ) < 2 * k) (hs : 0 < σ) (hd : σ < n)

open SobolevSpace.GraphSpace.DifferenceQuotient
variable (c : EulerPath σ Z T)

def lowConstant (σ : ℝ) (Z : StateSpace n (k+1)) (M K : ℝ) :=
  lowCoeff σ (nearMass n σ) M ‖massClass Z.1‖ ‖Z.2.val.1‖ K n

omit [NeZero n] in
theorem lowConstant_pos (hs : 0 < σ) {M K : ℝ} (hM : 0 ≤ M) (hK : 0 ≤ K) :
    0 ≤ lowConstant σ Z M K := by
  have hn : 0 ≤ nearMass n σ := near_mass_pos n σ
  unfold lowConstant lowCoeff
  positivity

variable {M K : ℝ} (hp : NonnegativeData Z) (hM : 0 ≤ M)
    (hr : ∀ t ∈ Icc (0:ℝ) T, ∀ x, |c.rho t x| ≤ M)
    (hK : 0 ≤ K) (hcut : ∀ R : ℝ, 0 < R → ∀ x : Pt n,
      ‖fderiv ℝ (radialCutoff R) x‖ ≤ K * R⁻¹)
include hk hs hd hp hM hr hK hcut

theorem EulerPath.low_integrated (j : t ∈ Icc (0:ℝ) T) :
    c.low t ≤ c.low 0 + accum (c.lowRate M K) t := by
  have ha := c.P_estimate hk hM hr j
  have hb := c.H_estimate hk hs hd hp hM hr j
  have hc := c.J_estimate hk hs hd hp hK hcut j
  have h1 := c.pRate_cont hk M
  have h2 := c.hRate_cont hk M
  have h3 : Continuous (fun r => (n:ℝ)*c.jRate K r) := continuous_const.mul (c.jRate_cont hk K)
  have h12 : Continuous (fun r => c.pRate M r + c.hRate M r) := h1.add h2
  unfold EulerPath.low EulerPath.lowRate accum
  rw [intervalIntegral.integral_add (h12.intervalIntegrable _ _)
      (h3.intervalIntegrable _ _),
    intervalIntegral.integral_add (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul]
  unfold accum at ha hb hc
  linarith only [ha,hb,hc]

theorem EulerPath.low_growth (j : t ∈ Icc (0:ℝ) T) :
    c.low t ≤ c.low 0 * Real.exp (lowConstant σ Z M K*(t+accum c.G t)) := by
  let C := lowConstant σ Z M K
  let g := fun r => C*(1+c.G r)
  have hg := (c.jet_cont hk).1
  have h1 : Continuous g := continuous_const.mul (continuous_const.add hg)
  have h2 : Continuous (c.lowRate M K) :=
    ((c.pRate_cont hk M).add (c.hRate_cont hk M)).add (continuous_const.mul (c.jRate_cont hk K))
  have h3 : 0 ≤ C := lowConstant_pos hs hM hK
  have h4 (r) : 0 ≤ g r := mul_nonneg h3 (add_nonneg zero_le_one (c.jet_pos hk r).1)
  have he : accum g t = C*(t+accum c.G t) := by
    unfold accum g
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add
      intervalIntegrable_const (hg.intervalIntegrable _ _)]
    simp
  rw [← he]
  refine accum_gronwall h1 h2 h4 (fun _ => c.low_integrated hk hs hd hp hM hr hK hcut) ?_ j
  intro r _
  exact low_algebra (c.P_pos hk r) (c.jet_pos hk r).2 (c.J_pos r) (c.jet_pos hk r).1
    (Nat.cast_nonneg _) hs hM (near_mass_pos n σ) (norm_nonneg _) (norm_nonneg _) hK

end
end EAS.Mild
#print axioms EAS.Mild.lowConstant_pos
#print axioms EAS.Mild.EulerPath.low_integrated
#print axioms EAS.Mild.EulerPath.low_growth

