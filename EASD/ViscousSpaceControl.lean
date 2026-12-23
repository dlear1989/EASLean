import EASD.ViscousDensityProjection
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

omit [NeZero n] in
theorem norm_columns_aux {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (L : Pt n →L[ℝ] F) :
    ‖L‖ ≤ ∑ i : Fin n, ‖L (EuclideanSpace.single i (1 : ℝ))‖ := by
  apply L.opNorm_le_bound (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  intro v
  have hv : (∑ i : Fin n, v i • EuclideanSpace.single i (1 : ℝ)) = v := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v
  have he : L v = ∑ i : Fin n, v i • L (EuclideanSpace.single i (1 : ℝ)) := by
    nth_rw 1 [← hv]
    rw [map_sum]
    simp only [map_smul]
  rw [he]
  calc
    _ ≤ ∑ i : Fin n, ‖v i • L (EuclideanSpace.single i (1 : ℝ))‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin n, ‖v‖ * ‖L (EuclideanSpace.single i (1 : ℝ))‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (PiLp.norm_apply_le v i) (norm_nonneg _)
    _ = _ := by rw [← Finset.mul_sum]; ring

omit [NeZero n] in
theorem diff_comp_aux {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (P : X →L[ℝ] F) {g : Pt n → X}
    (h : ContDiff ℝ (⊤ : ℕ∞) g) : Differentiable ℝ (P ∘ g) :=
  P.differentiable.comp (h.differentiable (by simp))

omit [NeZero n] in
theorem space_control {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (P : StateSpace n (k+1) →L[ℝ] F)
    (hp : ∀ X a, ‖P (shiftState X a)‖ ≤ ‖P X‖)
    (hu : ContDiff ℝ (⊤ : ℕ∞) (shiftPath u)) (s : Icc (0:ℝ) T)
    {M : ℝ} (hb : ∀ i, ‖P (derivativePath u [i] s)‖ ≤ M) (x y : Pt n) :
    ‖P (shiftState (u s) x) - P (shiftState (u s) y)‖ ≤ n * M * ‖x-y‖ := by
  have hc := smooth_at_time hu s
  let f := P ∘ shiftState (u s)
  have hd : Differentiable ℝ f := @diff_comp_aux n (StateSpace n (k+1)) F _ (stateNormed n (k+1)) _ _ P _ hc
  have hg (a : Pt n) (i : Fin n) : ‖iteratedPartialDeriv [i] f a‖ ≤ M := by
    have he := @map_partials n (StateSpace n (k+1)) F _ (stateNormed n (k+1)) _ _ P _ hc [i]
    have hr := (congrArg (fun z => shiftState z a) (derivativePath_apply hu [i] s)).trans
      (partial_state hc [i] a)
    have hh : iteratedPartialDeriv [i] f a = P (shiftState (derivativePath u [i] s) a) :=
      (congrFun he a).trans (congrArg P hr.symm)
    exact (congrArg norm hh).le.trans ((hp _ _).trans (hb i))
  have ha (a : Pt n) : ‖fderiv ℝ f a‖ ≤ n * M := by
    apply (norm_columns_aux _).trans
    change (∑ i : Fin n, ‖iteratedPartialDeriv [i] f a‖) ≤ _
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
      Finset.sum_le_sum (s := Finset.univ) (fun i _ => hg a i)
  exact (convex_univ).norm_image_sub_le_of_norm_fderiv_le (fun a _ => hd a)
    (fun a _ => ha a) (mem_univ y) (mem_univ x)

end
end EAS.Mild
#print axioms EAS.Mild.norm_columns_aux
#print axioms EAS.Mild.diff_comp_aux
#print axioms EAS.Mild.space_control

