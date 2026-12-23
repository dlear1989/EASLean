import EASD.CommonSlab
open PDE
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace EAS.MixedSobolev EAS.DataApproximation
open EAS.HomogeneousEmbedding EAS.HomogeneousInterpolation
local notation "Pt" => EAS.MixedSobolev.Point
open scoped Gradient Laplacian ENNReal Sobolev Topology
namespace EAS.UniformTime
noncomputable section
variable {n k : ℕ} [NeZero n] {T ε σ : ℝ}

namespace Slab
variable (p : Slab n k σ ε T)

theorem slice_smooth (t : ℝ) : ContDiff ℝ 2 (fun x => p.R (x,t)) :=
  (p.smooth.of_le (by norm_num : (2:WithTop ℕ∞) ≤ 3)).comp
    (contDiff_id.prodMk contDiff_const)

theorem density_rhs_continuous :
    ContinuousOn (fun q : ℝ × Pt n => densityScalarEvolution ε (fun x => p.R (x,q.1))
      (p.u q.1) (PDE.divergence (p.u q.1)) q.2) (Ioo 0 T ×ˢ univ) := by
  have hh : Continuous (fun q : ℝ × Pt n => fderiv ℝ p.R (q.2,q.1) (0,1)) :=
    (((p.smooth.fderiv_right (m := 0) (by norm_num)).continuous.comp
      continuous_swap).clm_apply continuous_const)
  apply hh.continuousOn.congr
  rintro ⟨t,x⟩ ht
  have hd : HasDerivAt (fun s : ℝ => (x,s)) (0,1) t :=
    (hasDerivAt_const t x).prodMk (hasDerivAt_id' t)
  exact (p.density t ht.1 x).unique
    (((p.smooth.differentiable (by norm_num)) (x,t)).hasFDerivAt.comp_hasDerivAt t hd)

theorem low_bounds (hk : (n : ℝ) < 2 * k)
    (hs : 0 < σ) (hd : σ < n) (hε : 0 ≤ ε) :
    ∀ a ∈ Icc 0 T, (∀ x, 0 ≤ p.R (x,a)) ∧ ‖p.r a‖ = ‖p.r 0‖ ∧ p.speed a ≤ p.speed 0 := by
  intro a ha
  have hz : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl,ha.1.trans ha.2⟩
  have hm : (n : ℝ) < 2 * (k+1 : ℕ) := by push_cast; linarith
  obtain ⟨H,hH,hgrad⟩ := velocity_derivative_bounds hk
  obtain ⟨b,hb,hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0,hz⟩ p.high_continuous
  have hc : ContinuousOn (fun t => ‖densityBoundedClass hm (p.S t)‖) (Icc 0 T) := by
    simp only [densityBoundedClass_eq_operator]
    exact ((sobolevBoundedBaseCLM hm).continuous.comp_continuousOn p.cs).norm
  obtain ⟨d,_,hmd⟩ := isCompact_Icc.exists_isMaxOn ⟨0,hz⟩ hc
  have hρ (t : ℝ) (ht : t ∈ Icc 0 T) (x : Pt n) : |p.R (x,t)| ≤ ‖densityBoundedClass hm (p.S d)‖ := by
    have he := (densityBoundedClass_ae hm (p.S t)).symm.trans
      ((p.repS t ht).symm.trans (p.repR t ht))
    exact (continuous_class_bound _ (p.slice_smooth t).continuous he x).trans (@hmd t ht)
  have hv (t : ℝ) (ht : t ∈ Icc 0 T) (x : Pt n) : ‖p.u t x‖ ≤ p.high b :=
    (p.speed_le t ht x).trans ((le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans (@hmax t ht))
  have hq (t : ℝ) (ht : t ∈ Ioo 0 T) (x : Pt n) :
      -((n:ℝ)*(H*p.high b)) ≤ PDE.divergence (p.u t) x := by
    have h := Ioo_subset_Icc_self ht
    rw [density_divergence_eq_trace _ _ ((p.space t ht).differentiable (by norm_num) x)]
    have hh := (hgrad (p.U t) (p.u t) (p.space t ht) (p.repU t h) x).1
    exact (abs_le.mp ((densityTraceCLM_bound _).trans (mul_le_mul_of_nonneg_left
      (hh.trans (mul_le_mul_of_nonneg_left (@hmax t h) hH)) (Nat.cast_nonneg n)))).1
  obtain ⟨hpos,he,hv'⟩ := EAS.Viscous.mass_maximum (ρ := fun t x => p.R (x,t)) (u := p.u)
    hs hd hε (mul_nonneg (Nat.cast_nonneg n) (mul_nonneg hH (p.high_nonneg b)))
    (p.high_nonneg b) (show 0 ≤ p.speed 0 from norm_nonneg _) p.r p.cr p.repR
    (p.smooth.continuous.comp continuous_swap).continuousOn p.joint p.density_rhs_continuous
    hρ hv hq p.initial (p.speed_le 0 hz) (fun t _ => p.slice_smooth t)
    p.space p.density p.velocity a ha
  refine ⟨hpos,he,?_⟩
  have hae : ∀ᵐ x ∂volume, ‖(p.U a).val.1 x‖ ≤ p.speed 0 := by
    filter_upwards [p.repU a ha] with x hx
    rw [hx]
    exact hv' x
  change ‖(p.U a).val.1‖ ≤ p.speed 0
  rw [Lp.norm_def,eLpNorm_exponent_top (Lp.aestronglyMeasurable _)]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (eLpNormEssSup_le_of_ae_bound hae)).trans_eq (ENNReal.toReal_ofReal (norm_nonneg _))
end Slab

end
end EAS.UniformTime
#print axioms EAS.UniformTime.Slab.slice_smooth
#print axioms EAS.UniformTime.Slab.density_rhs_continuous
#print axioms EAS.UniformTime.Slab.low_bounds
