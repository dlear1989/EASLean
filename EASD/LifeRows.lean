import EASD.LifeCutLimit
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

def EulerPath.oneRow (t : ℝ) : W^{1,1}(ℝ^n) :=
  VectorValued.scalarEquiv (c.atTime t).1.val.2

def EulerPath.gradRow (i : Fin n) (t : ℝ) : Mass n :=
  toVolume ((c.oneRow t).val (singleDerivIndex n i))

def EulerPath.J (t : ℝ) := ∑ i, ‖c.gradRow i t‖

def EulerPath.diffRow (i : Fin n) (h t : ℝ) : Mass n :=
  toVolume (differenceQuotientLp 1 i h (wkpBaseCoordinateCLM (c.oneRow t)))

def EulerPath.R (t : ℝ) := c.rho (pin c.positive.le t)
def EulerPath.V (t : ℝ) := c.vel (pin c.positive.le t)

omit [NeZero n] in
theorem EulerPath.one_ae (t : ℝ) :
    baseRepresentative (c.oneRow t) =ᵐ[volume] c.R t :=
  (massClass_ae (c.atTime t).1).symm.trans (c.density _)

omit [NeZero n] in
theorem EulerPath.grad_ae (i : Fin n) (t : ℝ) :
    ⇑(c.gradRow i t) =ᵐ[volume] PDE.partialDeriv i (c.R t) :=
  (toVolume_ae _).trans (first_ae (m:=0) (c.oneRow t) i (c.spaceR _) (c.one_ae t))

omit [NeZero n] in
theorem EulerPath.diff_ae (i : Fin n) (h t : ℝ) :
    ⇑(c.diffRow i h t) =ᵐ[volume] spatialDQ i h (c.R t) := by
  refine (toVolume_ae _).trans ((differenceQuotientLp_apply_ae 1 i h
    (wkpBaseCoordinateCLM (c.oneRow t))).trans ?_)
  filter_upwards [translate_ae (coordinateStep i h) (c.one_ae t),c.one_ae t] with x hx hy
  exact congrArg (h⁻¹ * ·) (congrArg₂ (· - ·) hx hy)

omit [NeZero n] in
theorem EulerPath.diff_bound (i : Fin n) {h : ℝ} (hh : h ≠ 0) (t : ℝ) :
    ‖c.diffRow i h t‖ ≤ c.J t := by
  apply le_trans _ (Finset.single_le_sum (f:=fun i => ‖c.gradRow i t‖)
    (fun j _ => norm_nonneg _) (Finset.mem_univ i))
  rw [EulerPath.gradRow,toVolume.norm_map,EulerPath.diffRow,toVolume.norm_map]
  exact norm_differenceQuotientLp_base_le_deriv_of_ne_top 1 (by simp) i hh (c.oneRow t)

omit [NeZero n] in
theorem EulerPath.diff_limit (i : Fin n) (t : ℝ) :
    Tendsto (fun j : ℕ => c.diffRow i (1/((j:ℝ)+1)) t) atTop (𝓝 (c.gradRow i t)) :=
  (toVolume.continuous.tendsto _).comp
    (tendsto_differenceQuotientLp_base_of_ne_top 1 (by simp) i (c.oneRow t) _
      tendsto_one_div_add_atTop_nhds_zero_nat (fun j => by positivity))

end
end EAS.Mild
#print axioms EAS.Mild.EulerPath.one_ae
#print axioms EAS.Mild.EulerPath.grad_ae
#print axioms EAS.Mild.EulerPath.diff_ae
#print axioms EAS.Mild.EulerPath.diff_bound
#print axioms EAS.Mild.EulerPath.diff_limit

