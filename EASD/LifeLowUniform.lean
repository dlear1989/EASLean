import EASD.LifeLow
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

omit [NeZero n] in
theorem EulerPath.low_init (b : EulerPath σ Z S) : c.low 0 = b.low 0 := by
  have he := (c.same_at b _ _).mp (c.initial.trans b.initial.symm)
  have hc : pin c.positive.le 0 = 0 := pin_eq _ (left_mem_Icc.mpr c.positive.le)
  have hb : pin b.positive.le 0 = 0 := pin_eq _ (left_mem_Icc.mpr b.positive.le)
  have hw : c.atTime 0 = b.atTime 0 := by
    rw [c.atTime_eq (left_mem_Icc.mpr c.positive.le),
      b.atTime_eq (left_mem_Icc.mpr b.positive.le),c.initial,b.initial]
  change c.rho 0 = b.rho 0 ∧ c.vel 0 = b.vel 0 at he
  unfold EulerPath.low EulerPath.P EulerPath.R EulerPath.H EulerPath.uJet2 EulerPath.uJet
    EulerPath.J EulerPath.gradRow EulerPath.oneRow
  rw [hc,hb,he.1,he.2,hw]

include hk in
theorem EulerPath.low_pos (t : ℝ) : 0 ≤ c.low t :=
  add_nonneg (add_nonneg (c.P_pos hk t) (c.jet_pos hk t).2) (c.J_pos t)

include hk hs hd
theorem finite_integral_low (hL : IsLUB (lifetimes σ Z) L)
    (hp : NonnegativeData Z) (hi : IntegrableOn (lifeG σ Z) (Ico 0 L)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {T : ℝ} (c : EulerPath σ Z T), ∀ t ∈ Icc (0:ℝ) T,
      c.P t + c.H t + c.J t ≤ B := by
  obtain ⟨A,_,ha⟩ := lifeG_integral_cap hk hs hd hL hp hi
  obtain ⟨M,hM,hr⟩ := finite_integral_density hk hs hd hL hp hi
  obtain ⟨K,hK,hcut⟩ := PDE.Analysis.exists_norm_fderiv_radialCutoff_le n
  obtain ⟨S,hS⟩ := lifetimes_nonempty hk hs hd hp
  obtain ⟨b⟩ := hS
  have hb := b.low_pos hk 0
  refine ⟨b.low 0 * Real.exp (lowConstant σ Z M K*(L+A)),by positivity,?_⟩
  intro T c t j
  apply (c.low_growth hk hs hd hp hM (hr c) hK hcut j).trans
  rw [c.low_init b]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (add_le_add (j.2.trans (hL.1
      (show T ∈ lifetimes σ Z from ⟨c⟩))) (ha c t j)) (lowConstant_pos hs hM hK))) hb

end
end EAS.Mild
#print axioms EAS.Mild.EulerPath.low_init
#print axioms EAS.Mild.EulerPath.low_pos
#print axioms EAS.Mild.finite_integral_low

