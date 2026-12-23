import EASD.VelocityTransportCommutator
import PDE.Spaces.Sobolev.Approximation.Mollification.TransportTime
import PDE.Analysis.MeasureTheory.StronglyMeasurable.Weak
import EASD.ViscousJointForce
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

attribute [local instance] stateNormed
local instance (n k : ℕ) (T : ℝ) : NormedSpace ℝ (Path (StateSpace n k) T) :=
  @pathNormed (StateSpace n k) _ (stateNormed n k) T
variable {T ε : ℝ} (hT : 0 ≤ T) [NeZero n] (hk : (n : ℝ) < 2 * k)
variable {σ δ : ℝ} (hs : 0 < σ) (hd : σ < n) (hε : 0 < ε)
    (μ : Mollifier n) (hδ : 0 < δ)
    {u : Path (StateSpace n (k+1)) T} {v : Path (StateSpace n (k+1)) T}

variable {Z : StateSpace n (k+1)} {hk : (n : ℝ) < 2 * k} {hs : 0 < σ} {hd : σ < n}
  {μ : Mollifier n} (b : TimedFamily hk hs hd μ Z)

variable {b : TimedFamily hk hs hd μ Z} (p : LocalExtraction b)

variable {p : LocalExtraction b} (w : BoundedLimit p)
open scoped NNReal

def BoundedLimit.state (t : ℝ) := w.W (projIcc 0 b.T b.ht.le t)

theorem BoundedLimit.velocity_continuous : Continuous (fun t => (w.state t).2.val.1) := by
  have hc : LipschitzWith ⟨b.C,b.nonneg⟩ (fun s => (w.W s).2.val.1) := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    rw [dist_eq_norm,Subtype.dist_eq,dist_eq_norm]
    exact w.speed_lipschitz s t
  exact hc.continuous.comp continuous_projIcc

def BoundedLimit.coeff (i : Fin n) (t : ℝ) :=
  velocityComponentW1CLM (velocityExponent (orderBound hk)) i (w.state t).2

theorem BoundedLimit.coeff_cont (i : Fin n) :
    Continuous (fun t => (w.coeff i t).val (baseIndex n 1)) := by
  let L : Pt n →L[ℝ] ℝ := EuclideanSpace.proj i
  have he (t : ℝ) : (w.coeff i t).val (baseIndex n 1) =
      toDomain (L.compLp (w.state t).2.val.1) := by
    apply Lp.ext
    simp only [domainMeasure,Measure.restrict_univ]
    filter_upwards [velocityComponentW1_base_ae (velocityExponent (orderBound hk)) (w.state t).2 i,
      L.coeFn_compLp (w.state t).2.val.1,toDomain_ae (L.compLp (w.state t).2.val.1)] with x hx hy hz
    exact hx.trans (hz.trans hy).symm
  simp_rw [he]
  exact toDomain.continuous.comp ((L.compLpL ∞ volume).continuous.comp w.velocity_continuous)

theorem BoundedLimit.coeff_cap (i : Fin n) :
    ∃ B : ℝ≥0, ∀ t, (∑ l : Fin n, ‖(w.coeff i t).val (singleDerivIndex n l)‖) ≤ B := by
  let L := velocityComponentW1CLM (velocityExponent (orderBound hk)) i
  have hm : 0 ≤ limitCap Z := by
    unfold limitCap
    exact mul_nonneg (by positivity) (sizeLimit_nonneg Z)
  refine ⟨⟨n*(‖L‖*limitCap Z),by positivity⟩,fun t => ?_⟩
  have hb : ‖w.coeff i t‖ ≤ ‖L‖*limitCap Z :=
    (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      ((norm_snd_le (w.state t)).trans (w.bound _)) L.opNorm_nonneg)
  change _ ≤ (n:ℝ)*(‖L‖*limitCap Z)
  simpa only [wkpCoordinateCLM_apply,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
    Finset.sum_le_sum (s:=Finset.univ) (fun l _ =>
      (wkpCoordinateCLM_norm_le (singleDerivIndex n l) (w.coeff i t)).trans hb)

end
end EAS.Mild
#print axioms EAS.Mild.BoundedLimit.velocity_continuous
#print axioms EAS.Mild.BoundedLimit.coeff_cont
#print axioms EAS.Mild.BoundedLimit.coeff_cap

