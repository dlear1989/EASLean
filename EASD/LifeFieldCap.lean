import EASD.LifeRowEnergy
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


open scoped InnerProductSpace
local instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩

theorem BoundedLimit.field_cap {L : ℝ} (t : ℝ)
    (hl : coefficientSize hk (w.state t) ≤ L) (j : Fin n) :
    ‖w.field t j‖ ≤ (Fintype.card (DerivIndex n 1):ℝ)*L := by
  obtain ⟨ha,_,_,hv,_⟩ := low_bounds hk _ hl
  have hj : weakJacobianSize (orderBound hk) (w.state t).2 ≤ L :=
    (le_add_of_nonneg_right (norm_nonneg _)).trans
      ((le_add_of_nonneg_right (norm_nonneg _)).trans ha)
  rw [w.field_eq]
  let U := (w.state t).2
  let V := densityVelocityCoefficients (orderBound hk) U j
  have h (a : DerivIndex n 1) : ‖V.val a‖ ≤ L := by
    have he : ‖V.val a‖ = ‖wholeSpaceRowCLM ∞ (V.val a)‖ :=
      (LinearIsometry.norm_map _ _).symm
    rw [he]
    unfold V
    rcases a.eq_baseIndex_or_eq_singleDerivIndex with rfl | ⟨i,rfl⟩
    · rw [densityVelocityCoefficients_base]
      have hp : ‖(EuclideanSpace.proj j : Pt n →L[ℝ] ℝ)‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one
          (fun v => by rw [one_mul]; exact PiLp.norm_apply_le v j)
      exact (mapHomogeneous_base_norm _ U).trans
        ((mul_le_of_le_one_left (norm_nonneg _) hp).trans hv)
    · rw [densityVelocityCoefficients_deriv]
      exact (weakJacobianSize_coordinate _ U i j).trans hj
  apply (PiLp.norm_le_sum_norm V.val).trans
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
    Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h i)

theorem BoundedLimit.diag_cap {L : ℝ} (t : ℝ)
    (hl : coefficientSize hk (w.state t) ≤ L) :
    diagSum (w.field t) ≤ L := by
  obtain ⟨ha,_,_,_,_⟩ := low_bounds hk _ hl
  rw [w.field_eq]
  exact (densityVelocityCoefficients_div_bound _ _).trans
    ((le_add_of_nonneg_right (norm_nonneg _)).trans
      ((le_add_of_nonneg_right (norm_nonneg _)).trans ha))

end
end EAS.Mild
#print axioms EAS.Mild.BoundedLimit.field_cap
#print axioms EAS.Mild.BoundedLimit.diag_cap

