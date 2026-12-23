import EASD.MildAdvectPath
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
variable {u : Path (StateSpace n k) T}
variable {Z W : StateSpace n k}
variable {σ δ : ℝ} (hk0 : 0 < k) (hs : 0 < σ) (hd : σ < n) (hε : 0 < ε)
    (μ : Mollifier n) (hδ : 0 < δ) {v : Path (StateSpace n k) T}


omit [NeZero n] in
theorem path_vel_sum {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (M : X →L[ℝ] HeatLp n ∞ (Pt n)) (f : Fin n → Path X T) (s : Icc (0:ℝ) T)
    (b : Fin n → Pt n → Pt n) (hb : ∀ i, ⇑(M (f i s)) =ᵐ[volume] b i) :
    ⇑(M ((-(∑ i, f i)) s)) =ᵐ[volume] fun x => -(∑ i, b i x) := by
  rw [ContinuousMap.neg_apply,ContinuousMap.sum_apply,map_neg,map_sum]
  refine (Lp.coeFn_neg _).trans (EventuallyEq.neg ?_)
  refine (Lp.coeFn_fun_finsetSum _ _).trans ?_
  filter_upwards [ae_all_iff.mpr hb] with x hx
  exact Finset.sum_congr rfl fun i _ => hx i

theorem advectSource_ae (hu : ContDiff ℝ (⊤ : ℕ∞) (shiftPath u))
    (q : Spatial u) (s : Icc (0:ℝ) T) :
    ⇑(advectSource hk μ u s).2.val.1 =ᵐ[volume]
      -vectorAdvection (u s).2.val.1 (fun y => q.V y s) := by
  refine @path_vel_sum n T (StateSpace n k) _ (stateNormed n k)
    ((ContinuousLinearMap.snd ℝ _ _).comp (observe n k))
    (fun i => stateProduct (stateRow hk μ i) u (derivativePath u [i])) s
    (fun i x => (u s).2.val.1 x i • PDE.partialDeriv i (fun y => q.V y s) x) ?_
  intro i
  have he := vectorRowMul_ae hk μ i (u s).2 (derivativePath u [i] s).2
  refine he.trans ?_
  filter_upwards [velocity_derivative hk hu q s [i]] with x hx
  rw [hx]
  rfl

end
end EAS.Mild
#print axioms EAS.Mild.path_vel_sum
#print axioms EAS.Mild.advectSource_ae

