import EASD.ViscousColumns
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
theorem sum_path_bound {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (P : X →L[ℝ] Y) (f : Fin n → Path X T)
    (s : Icc (0:ℝ) T) {C : ℝ} (h : ∀ i, ‖P (f i s)‖ ≤ C) :
    ‖P ((∑ i, f i) s)‖ ≤ n * C := by
  rw [ContinuousMap.sum_apply,map_sum]
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => h i)).trans_eq (by simp))

theorem velocitySource_eq (hu : ContDiff ℝ (⊤ : ℕ∞) (shiftPath u)) (s : Icc (0:ℝ) T) :
    (velocitySource (Nat.succ_pos k) (orderBound hk) hs hd μ u s).2.val.1 =
      forceBounded (Nat.succ_pos k) (orderBound hk) hs hd (u s).1 (u s).2 -
        advBase (orderBound hk) (u s).2 (u s).2 := by
  let q := Classical.choice (spatial_of_orbit (orderBound hk) hu)
  have he : (advectSource (orderBound hk) μ u s).2.val.1 =
      -advBase (orderBound hk) (u s).2 (u s).2 := by
    apply Lp.ext
    exact (advectSource_ae (orderBound hk) μ hu q s).trans
      ((Lp.coeFn_neg _).trans (advBase_ae (orderBound hk) (u s).2 (u s).2
        _ ((eval_spatial q.smoothV s).of_le (by simp)) (q.repV s)).neg).symm
  have hf : baseMap (forceCLM (Nat.succ_pos k) (orderBound hk) hs hd (u s).1 (u s).2) =
      forceBounded (Nat.succ_pos k) (orderBound hk) hs hd (u s).1 (u s).2 :=
    @closedGraphBilinearLift_base (DensitySpace n (k+1)) (VField n (k+1))
      (HeatLp n ∞ (Pt n)) (VField n (k+1)) _ (Submodule.normedSpace (densityGraph n (k+1)))
      _ _ _ _ _ _ _ _ _ (forceBounded (Nat.succ_pos k) (orderBound hk) hs hd)
      baseMap velocity_base_injective (force_range (Nat.succ_pos k) (orderBound hk) hs hd) _ _
  exact (congrArg₂ (· + ·) hf he).trans (sub_eq_add_neg _ _).symm

end
end EAS.Mild
#print axioms EAS.Mild.sum_path_bound
#print axioms EAS.Mild.velocitySource_eq

