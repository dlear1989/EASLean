import EASD.MildRateProjection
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
    {u : Path (StateSpace n (k+1)) T} {v w : Path (StateSpace n ((k+1)+2)) T}

theorem density_from_rate (hu : ContDiff ℝ (⊤ : ℕ∞) (shiftPath u))
    (q : Spatial u)
    (he : ∀ s, observe n (k+1) (u s) = observe n ((k+1)+2) (v s))
    (hw : ∀ s, observe n (k+1) (ratePath (Nat.succ_pos k) (orderBound hk) hs hd μ ε u s) =
      observe n ((k+1)+2) (w s))
    (ht : HasDerivAt (curve hT v) (curve hT w t) t) :
    RegularizedDensityPDE (densityVelocityCoefficients (orderBound hk) (curve hT u t).2)
      (densityCurve hT v t) (deriv (densityCurve hT v) t) (productCurve hT hk u t) ε := by
  let s := projIcc 0 T hT t
  have hr := observe_density_rep (he s) (q.repR s)
  have hv := observe_density_rep (hw s)
    (mass_rate_ae (orderBound hk) (Nat.succ_pos k) hs hd μ hu q s ε)
  have hq := product_rep (orderBound hk) (u s).2 (densityHGraphCLM (u s).1)
    (productCurve hT hk u t) (eval_spatial q.smoothV s) (q.repV s)
    ((mass_base _).symm.trans (q.repR s)) (productCurve_spec hT hk u t)
  rw [(density_rate hT ht).deriv]
  exact density_equation_of_rep (orderBound hk) (Nat.succ_pos k) (u s).2
    (densityCurve hT v t) (densityCurve hT w t) _ (eval_spatial q.smoothV s) (q.repV s)
    (eval_spatial q.smoothR s) hr hq hv

theorem mollified_evolution (Z : StateSpace n (k+1))
    (hu : Viscous hk hs hd hε hT (mollifyState μ hδ Z) u)
    (he : ∀ s, observe n (k+1) (u s) = observe n ((k+1)+2) (v s)) :
    Evolution hT hk σ ε u v := by
  have hc := shiftPath_smooth hT (orderBound hk) (Nat.succ_pos k) hs hd hε μ hδ Z hu
  let q := Classical.choice (spatial_of_orbit (orderBound hk) hc)
  obtain ⟨w,hw,ht⟩ := higher_mollified_rate hT (orderBound hk) (Nat.succ_pos k)
    hs hd hε μ hδ Z hu (by omega : k+1 ≤ (k+1)+2) he
  exact ⟨fun s h => (density_rate hT (ht s h)).differentiableAt,
    fun s h => density_from_rate hT hk hs hd μ hc q he hw (ht s h),
    fun _ h => mollified_velocity_equation hT (orderBound hk) (Nat.succ_pos k)
      hs hd hε μ hδ Z hu h,
    fun _ h => (velocity_rate hT (mollified_rate hT (orderBound hk) (Nat.succ_pos k)
      hs hd hε μ hδ Z hu h)).differentiableAt⟩

end
end EAS.Mild
#print axioms EAS.Mild.density_from_rate
#print axioms EAS.Mild.mollified_evolution

