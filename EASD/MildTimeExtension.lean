import EASD.MildOrbitRows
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
variable {T ε : ℝ} (hT : 0 ≤ T) 
variable {u : Path (StateSpace n k) T}
variable {Z W : StateSpace n k}

theorem row_cont {F : Rows n} (h : SpatialRows F) (a : List (Fin n)) (x : Pt n) :
    Continuous (F a x) := (h.cont a).comp (continuous_const.prodMk continuous_id)

theorem extend_rows (L : StateSpace n k →L[ℝ] ℝ) (hu : TimeReg hT m u) :
    ∃ F : Rows n, SpatialRows F ∧ (∀ a, ContDiff ℝ m (F a).uncurry) ∧
      ∀ a x t, t ∈ Icc (0:ℝ) T → F a x t = orbitRows hT L u a x t := by
  induction m generalizing u with
  | zero =>
    have hh := orbitRows_space hT L hu.space
    exact ⟨_,hh,fun a => contDiff_zero.mpr (hh.cont a),fun _ _ _ _ => rfl⟩
  | succ m ih =>
    let v := Classical.choose hu.2
    have hv : TimeReg hT m v := (Classical.choose_spec hu.2).1
    have hd : PathD hT u v := (Classical.choose_spec hu.2).2
    obtain ⟨G,hg,hc,he⟩ := ih hv
    have hf := orbitRows_space hT L hu.space
    have hp := primitive_spatial hf hg
    refine ⟨_,hp,rows_integrated hp (primitive_time _ hg) hc,?_⟩
    intro a x t ht
    have h1 : Continuous (orbitRows hT L u a x) :=
      row_cont hf a x
    have h2 : Continuous (G a x) := (hg.cont a).comp (continuous_const.prodMk continuous_id)
    have h3 (s : ℝ) (hs : s ∈ Ioo (0:ℝ) T) :
        HasDerivAt (orbitRows hT L u a x) (G a x s) s := by
      rw [he a x s (Ioo_subset_Icc_self hs)]
      exact orbitRows_time hT L hu.space hv.space hd a x hs
    have hh := pathD_integral _ _ h1 h2 h3 ht
    unfold primitiveRows
    rw [← hh]
    ring

theorem density_extension [NeZero n] (hk : (n : ℝ) < 2 * k)
    (hu : TimeReg hT 3 u) (q : Spatial u) :
    ∃ R : Pt n × ℝ → ℝ, ContDiff ℝ 3 R ∧
      ∀ t ∈ Icc (0:ℝ) T, (fun x => R (x,t)) = q.rho hT t := by
  obtain ⟨L,hL⟩ := density_point hk
  obtain ⟨F,_,hc,he⟩ := extend_rows hT L hu
  refine ⟨(F []).uncurry,by simpa using hc [],?_⟩
  intro t ht
  let s := projIcc 0 T hT t
  have hh := evaluate_rep hk L (fun Z => massClass Z.1) hL
    (eval_spatial q.smoothR s).continuous (q.repR s)
  funext x
  exact (he [] x t ht).trans ((congrFun (orbitRows_eq hT L hu.space [] t) x).trans
    (congrFun hh x))

end
end EAS.Mild
#print axioms EAS.Mild.row_cont
#print axioms EAS.Mild.extend_rows
#print axioms EAS.Mild.density_extension

