import EASD.LifeRows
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
theorem EulerPath.J_cont : Continuous c.J := by
  apply continuous_finsetSum
  intro i _
  have he (t : ℝ) : c.gradRow i t =
      wholeSpaceRowCLM 1 ((VectorValued.coordinateCLM (singleDerivIndex n i))
        (densityW11CLM (c.atTime t).1)) := by
    apply Lp.ext
    exact (toVolume_ae _).trans (wholeSpaceRowCLM_ae 1 _).symm
  simp_rw [he]
  exact ((wholeSpaceRowCLM 1).continuous.comp
    ((VectorValued.coordinateCLM _).continuous.comp
      (densityW11CLM.continuous.comp c.atTime_cont.fst))).norm

omit [NeZero n] in
theorem EulerPath.J_pos (t : ℝ) : 0 ≤ c.J t :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

omit [NeZero n] in
theorem EulerPath.grad_bound (t : ℝ) (i : Fin n) :
    Integrable (fun x => ‖PDE.partialDeriv i (c.R t) x‖) ∧
    (∫ x, ‖PDE.partialDeriv i (c.R t) x‖) ≤ c.J t := by
  have he := density_L1_representative _ _ (c.grad_ae i t)
  exact ⟨he.1.norm,he.2.le.trans (Finset.single_le_sum (f:=fun i => ‖c.gradRow i t‖)
    (fun j _ => norm_nonneg _) (Finset.mem_univ i))⟩

omit [NeZero n] in
theorem dq_cont {f : ℝ → Pt n → ℝ} (hT : 0 ≤ T) (hf : Continuous f.uncurry)
    (i : Fin n) (h : ℝ) :
    Continuous (Function.uncurry fun t => spatialDQ i h (f (pin hT t))) := by
  have hc : Continuous (pin hT) := continuous_subtype_val.comp continuous_projIcc
  have hh : Continuous (fun p : ℝ × Pt n => (pin hT p.1,p.2)) :=
    (hc.comp continuous_fst).prodMk continuous_snd
  have hj : Continuous (fun p : ℝ × Pt n => (pin hT p.1,p.2+coordinateStep i h)) :=
    (hc.comp continuous_fst).prodMk (continuous_snd.add continuous_const)
  exact continuous_const.mul ((hf.comp hj).sub (hf.comp hh))

end
end EAS.Mild
#print axioms EAS.Mild.EulerPath.J_cont
#print axioms EAS.Mild.EulerPath.J_pos
#print axioms EAS.Mild.EulerPath.grad_bound
#print axioms EAS.Mild.dq_cont

