import EASD.MildForceExistence
open SobolevSpace.Approximation Filter
open PDE
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace EAS.MixedSobolev EAS.DataApproximation
open EAS.HomogeneousEmbedding EAS.HomogeneousInterpolation
local notation "Pt" => EAS.MixedSobolev.Point
open scoped Gradient Laplacian ENNReal Sobolev Topology
namespace EAS.Mild
noncomputable section
variable {n k m : ℕ}

open EAS.UniformTime
variable [NeZero n] {σ : ℝ} (hk0 : 0 < k) (hk : (n : ℝ) < 2 * k)
  (hs : 0 < σ) (hd : σ < n)

def massMap : DensitySpace n k →L[ℝ] Mass n :=
  (wholeSpaceRowCLM 1).comp ((VectorValued.coordinateCLM (baseIndex n 1)).comp densityW11CLM)

def baseMap : VField n k →L[ℝ] Lp (Pt n) ∞ (volume : Measure (Pt n)) :=
  (ContinuousLinearMap.fst ℝ _ _).comp (graph n (k+1) (Pt n)).subtypeL

def forceBase (hk0 : 0 < k) (hk : (n : ℝ) < 2 * k)
    (hs : 0 < σ) (hd : σ < n) (R : DensitySpace n k) (U : VField n k) :=
  (force_exists hk0 hk hs hd R U).choose.val.1

theorem forceBase_ae (R : DensitySpace n k) (U : VField n k) :
    (forceBase hk0 hk hs hd R U : Pt n → Pt n) =ᵐ[volume]
      physicalAlignment σ (massMap R) (baseMap U) :=
  (force_exists hk0 hk hs hd R U).choose_spec.1

include hk0 hk hs hd in
theorem force_integrable (R : DensitySpace n k) (U : VField n k) :
    ∀ᵐ x ∂volume, Integrable (alignmentIntegrand σ (massMap R) (baseMap U) x) :=
  (force_exists hk0 hk hs hd R U).choose_spec.2.1

set_option maxHeartbeats 2400000 in
def forceLinear (hk0 : 0 < k) (hk : (n : ℝ) < 2 * k)
    (hs : 0 < σ) (hd : σ < n) :
    DensitySpace n k →ₗ[ℝ] VField n k →ₗ[ℝ] Lp (Pt n) ∞ (volume : Measure (Pt n)) := by
  let A := forceBase hk0 hk hs hd
  have he := forceBase_ae hk0 hk hs hd
  have hi := force_integrable hk0 hk hs hd
  refine LinearMap.mk₂ ℝ A ?_ ?_ ?_ ?_
  · intro R S U
    apply Lp.ext
    apply (he (R+S) U).trans
    apply EventuallyEq.trans _ (Lp.coeFn_add (A R U) (A S U)).symm
    rw [map_add]
    filter_upwards [he R U,he S U,hi R U,hi S U] with x hx hy hi1 hi2
    simp only [Pi.add_apply,A,hx,hy,physicalAlignment]
    rw [← integral_add hi1 hi2]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add (massMap R) (massMap S)] with y h
    simp only [alignmentIntegrand,h,Pi.add_apply,mul_add,add_smul]
  · intro c R U
    apply Lp.ext
    apply (he (c • R) U).trans
    apply EventuallyEq.trans _ (Lp.coeFn_smul c (A R U)).symm
    rw [map_smul]
    filter_upwards [he R U] with x hx
    simp only [Pi.smul_apply,A,hx,physicalAlignment]
    rw [← integral_smul]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul c (massMap R)] with y h
    simp only [alignmentIntegrand,h,Pi.smul_apply,smul_eq_mul,smul_smul]
    rw [mul_left_comm _ c]
  · intro R U V
    apply Lp.ext
    apply (he R (U+V)).trans
    apply EventuallyEq.trans _ (Lp.coeFn_add (A R U) (A R V)).symm
    rw [map_add]
    have hu := Lp.coeFn_add (baseMap U) (baseMap V)
    filter_upwards [he R U,he R V,hi R U,hi R V,hu] with x hx hy hi1 hi2 h
    simp only [Pi.add_apply,A,hx,hy,physicalAlignment]
    rw [← integral_add hi1 hi2]
    apply integral_congr_ae
    filter_upwards [hu] with y h'
    simp only [alignmentIntegrand,h,h',Pi.add_apply,smul_add,smul_sub]
    abel
  · intro c R U
    apply Lp.ext
    apply (he R (c • U)).trans
    apply EventuallyEq.trans _ (Lp.coeFn_smul c (A R U)).symm
    rw [map_smul]
    have hu := Lp.coeFn_smul c (baseMap U)
    filter_upwards [he R U,hu] with x hx h
    simp only [Pi.smul_apply,A,hx,physicalAlignment]
    rw [← integral_smul]
    apply integral_congr_ae
    filter_upwards [hu] with y h'
    simp only [alignmentIntegrand,h,h',Pi.smul_apply,← smul_sub,smul_smul]
    rw [mul_comm _ c]

end
end EAS.Mild
#print axioms EAS.Mild.forceBase_ae
#print axioms EAS.Mild.force_integrable
#print axioms EAS.Mild.forceLinear