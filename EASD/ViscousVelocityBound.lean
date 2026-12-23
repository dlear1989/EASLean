import EASD.ViscousVelocityRate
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
theorem visc_pair_bound {X Y F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : X →L[ℝ] Y →L[ℝ] F) (A : Y →L[ℝ] Y →L[ℝ] F) (x : X) (y : Y) (d : F)
    {M K : ℝ} (hx : ‖x‖ ≤ M) (hy : ‖y‖ ≤ M) (hd : ‖d‖ ≤ K)
    (he : 0 ≤ ε) (he' : ε ≤ 1) :
    ‖B x y - A y y + ε • d‖ ≤ ‖B‖ * M * M + ‖A‖ * M * M + K := by
  have hm := (norm_nonneg y).trans hy
  refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
    (add_le_add ((B.le_opNorm₂ _ _).trans ?_) ((A.le_opNorm₂ _ _).trans ?_))) ?_)
  · exact mul_le_mul (mul_le_mul_of_nonneg_left hx B.opNorm_nonneg) hy (norm_nonneg _)
      (mul_nonneg B.opNorm_nonneg hm)
  · exact mul_le_mul (mul_le_mul_of_nonneg_left hy A.opNorm_nonneg) hy (norm_nonneg _)
      (mul_nonneg A.opNorm_nonneg hm)
  · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg he]
    exact (mul_le_of_le_one_left (norm_nonneg _) he').trans hd

omit [NeZero n] in
theorem visc_pair_uniform {X Y F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : X →L[ℝ] Y →L[ℝ] F) (A : Y →L[ℝ] Y →L[ℝ] F) {M K : ℝ} (hm : 0 ≤ M) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : X) (y : Y) (d : F), ‖x‖ ≤ M → ‖y‖ ≤ M → ‖d‖ ≤ K →
      ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 → ‖B x y - A y y + ε • d‖ ≤ C :=
  ⟨‖B‖*M*M+‖A‖*M*M+K,by positivity,fun x y d hx hy hd _ => visc_pair_bound B A x y d hx hy hd⟩

include hk hs hd in
theorem velocity_rate_bound (M : ℝ) (hm : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {T : ℝ} {u : Path (StateSpace n (k+1)) T},
      ContDiff ℝ (⊤ : ℕ∞) (shiftPath u) → ∀ (s : Icc (0:ℝ) T), ‖u s‖ ≤ M →
      ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 →
      ‖(ratePath (Nat.succ_pos k) (orderBound hk) hs hd μ ε u s).2.val.1‖ ≤ C := by
  let H := Classical.choose (uniform_columns hk)
  have hH : 0 ≤ H := (Classical.choose_spec (uniform_columns hk)).1
  let B := forceBounded (Nat.succ_pos k) (orderBound hk) hs hd
  let A := advBase (orderBound hk)
  have hc := @visc_pair_uniform (DensitySpace n (k+1)) (VField n (k+1)) (HeatLp n ∞ (Pt n))
    _ (Submodule.normedSpace (densityGraph n (k+1))) _ _ _ _ B A M (n*(H*M)) hm (by positivity)
  let C := Classical.choose hc
  have hb := (Classical.choose_spec hc).2
  refine ⟨C,(Classical.choose_spec hc).1,?_⟩
  intro T u hu s hM ε he he'
  have hx : ‖(u s).1‖ ≤ M := (norm_fst_le (u s)).trans hM
  have hy : ‖(u s).2‖ ≤ M := (norm_snd_le (u s)).trans hM
  have hl : ‖(pathLap u s).2.val.1‖ ≤ n*(H*M) :=
    @sum_path_bound n T (StateSpace n (k+1)) (HeatLp n ∞ (Pt n)) _ (stateNormed n (k+1)) _ _
      ((ContinuousLinearMap.snd ℝ _ _).comp (observe n (k+1)))
      (fun i => derivativePath u [i,i]) s _ (fun i => ((Classical.choose_spec (uniform_columns hk)).2 hu s [i,i] (by simp)).trans
        (mul_le_mul_of_nonneg_left hy hH))
  change ‖(velocitySource (Nat.succ_pos k) (orderBound hk) hs hd μ u s).2.val.1 +
    ε • (pathLap u s).2.val.1‖ ≤ _
  rw [velocitySource_eq hk hs hd μ hu s]
  exact hb _ _ _ hx hy hl ε he he'

end
end EAS.Mild
#print axioms EAS.Mild.visc_pair_uniform
#print axioms EAS.Mild.visc_pair_bound
#print axioms EAS.Mild.velocity_rate_bound

