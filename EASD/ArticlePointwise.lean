import EASD.ArticleInitial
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

open EAS.DMirror
open scoped BoundedContinuousFunction
variable {d : ℕ} {σ : ℝ} {Z : StateSpace (d+1) (k+1)}
    (hk : ((d+1 : ℕ) : ℝ) < 2 * k) (hs : 0 < σ) (hd : σ < (d+1 : ℕ))
    (c : EulerPath σ Z T)

variable {r : OriginSpace d → ℝ} {v : OriginSpace d → OriginSpace d}

theorem InitialFields.velocity_norm (a : InitialFields Z r v) :
    ENNReal.ofReal ‖Z.2.val.1‖ = eLpNorm v ∞ volume := by
  rw [← eLpNorm_congr_ae a.velocity,Lp.norm_def,ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]

include hk hs hd
/-- The manuscript's second theorem, parametric only in the compact theorem from
the main checkout. Initial symmetry and sign are imposed on the given data. -/
theorem pointwise_of_compact (H : CompactBound) (a : InitialFields Z r v)
    (he : ∀ j x, r (reflectCoord j x) = r x)
    (hv : ∀ j x, v (reflectCoord j x) = reflectCoord j (v x))
    (ho : ∀ j : Fin d, ∀ x, 0 ≤ x j.succ * (v x) j.succ)
    (hn : compressionAt σ r v < 0) :
    ∃ L : ℝ, 0 < L ∧ IsLUB (lifetimes σ Z) L ∧ live σ Z = Ico 0 L ∧
      lifeRho σ Z 0 = r ∧ lifeVel σ Z 0 = v ∧
      L ≤ 1 / (-compressionAt σ r v) ∧
      (∫⁻ s in Ico (0:ℝ) L, eLpNorm (fderiv ℝ (lifeVel σ Z s)) ∞ volume) = ⊤ ∧
      (⨆ s ∈ Ico (0:ℝ) L, eLpNorm (lifeVel σ Z s) ∞ volume) ≤ eLpNorm v ∞ volume := by
  obtain ⟨hr,hu⟩ := a.initial_eq hk hs hd
  have h : BreakdownData σ (lifeRho σ Z 0) (lifeVel σ Z 0) := by
    rw [hr,hu]
    exact ⟨he,hv,ho,hn⟩
  obtain ⟨L,hl,hL,hj,ht,hg,_,hb⟩ := finite_breakdown_of_compact hk hs hd H a.data h
  rw [hr,hu] at ht
  exact ⟨L,hl,hL,hj,hr,hu,ht,hg,hb.trans_eq a.velocity_norm⟩

end
end EAS.Mild
#print axioms EAS.Mild.InitialFields.velocity_norm
#print axioms EAS.Mild.pointwise_of_compact

