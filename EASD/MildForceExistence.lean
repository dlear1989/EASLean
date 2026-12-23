import EASD.ExactInitialTime
import EASD.ExactTime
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

omit [NeZero n] in
theorem mass_base (R : DensitySpace n k) :
    (massClass R : Pt n → ℝ) =ᵐ[volume] baseRepresentative (densityHGraphCLM R) := by
  apply (massClass_ae R).trans
  change (densityBase 1 R.val.2 : Pt n → ℝ) =ᵐ[volume] (densityBase 2 R.val.1 : Pt n → ℝ)
  have hh := ((mem_densityGraph_iff_ae R.val).mp R.property).symm
  simpa only [domainMeasure,TopologicalSpace.Opens.coe_top,Measure.restrict_univ] using hh

omit [NeZero n] in
theorem mass_norm (R : DensitySpace n k) : ‖massClass R‖ ≤ ‖R‖ := by
  have hh : ‖massClass R‖ = ‖R.val.2.val (baseIndex n 1)‖ := by
    unfold massClass wholeSpaceRowCLM
    exact LinearIsometry.norm_map _ _
  rw [hh]
  exact (VectorValued.norm_coordinate_le _ R.val.2).trans (le_max_right _ _)

set_option maxHeartbeats 850000 in
include hk0 hk hs hd in
theorem force_exists (R : DensitySpace n k) (U : VField n k) :
    ∃ F : VField n k,
      ((F.val.1 : Pt n → Pt n) =ᵐ[volume] physicalAlignment σ (massClass R) U.val.1) ∧
      (∀ᵐ x ∂volume, Integrable (alignmentIntegrand σ (massClass R) U.val.1 x)) ∧
      ‖F.val.1‖ ≤ (‖sobolevBoundedBaseCLM hk‖ * |∫ z : Pt n, nearKernel σ z| + 1) *
        2 * ‖R‖ * ‖U‖ := by
  let S := densityHGraphCLM R
  have hr := mass_base R
  have hi := (density_L1_representative _ _ hr).1
  obtain ⟨_,_,h⟩ := alignment_high_sobolev hk0 hk hs hd
  obtain ⟨ρ,u,F,he,hc,hu,huc,hf,_⟩ := h U S hi
  have he' := hr.trans he
  have hρ := hi.congr he
  have hb := continuous_class_bound (densityBoundedClass hk S) hc
    ((densityBoundedClass_ae hk S).symm.trans he)
  have hv := continuous_class_bound _ huc.continuous hu
  have hz (x : Pt n) := alignment_zero hs hd hρ hb huc.continuous hv x
  refine ⟨F,hf.trans (physicalAlignment_congr he'.symm hu.symm),?_,?_⟩
  · filter_upwards [hu] with x hx
    apply (hz x).1.congr
    filter_upwards [he',hu] with y hy hy'
    simp only [alignmentIntegrand,hx,hy,hy']
  · have hS : ‖S‖ ≤ ‖R‖ := by
      rw [show S = densityHGraphCLM R from rfl,norm_densityHGraph]
      exact le_max_left _ _
    have hD : ‖densityBoundedClass hk S‖ ≤ ‖sobolevBoundedBaseCLM hk‖ * ‖R‖ := by
      rw [densityBoundedClass_eq_operator]
      exact (sobolevBoundedBaseCLM hk).le_opNorm S |>.trans
        (mul_le_mul_of_nonneg_left hS (sobolevBoundedBaseCLM hk).opNorm_nonneg)
    have hV : ‖U.val.1‖ ≤ ‖U‖ := le_max_left _ _
    have h1 := (density_L1_representative _ _ he').2.trans_le (mass_norm R)
    let L := ‖sobolevBoundedBaseCLM hk‖ * |∫ z : Pt n, nearKernel σ z| + 1
    have hl : 0 ≤ L := by unfold L; positivity
    have ha : ∀ᵐ x ∂volume, ‖F.val.1 x‖ ≤ L*2*‖R‖*‖U‖ := by
      filter_upwards [hf] with x hx
      rw [hx]
      apply (hz x).2.trans
      have hh := (mul_le_mul_of_nonneg_left (le_abs_self (∫ z : Pt n, nearKernel σ z))
        (norm_nonneg (densityBoundedClass hk S))).trans
        (mul_le_mul_of_nonneg_right hD (abs_nonneg _))
      have ht : _ ≤ L*‖R‖ := (add_le_add hh h1).trans_eq (by unfold L; ring)
      exact (mul_le_mul ht (mul_le_mul_of_nonneg_left hV (by norm_num : (0:ℝ) ≤ 2))
        (by positivity) (by positivity)).trans_eq (by ring)
    rw [Lp.norm_def,eLpNorm_exponent_top (Lp.aestronglyMeasurable _)]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (eLpNormEssSup_le_of_ae_bound ha)).trans_eq (ENNReal.toReal_ofReal
        (show 0 ≤ L*2*‖R‖*‖U‖ by positivity))

end
end EAS.Mild
#print axioms EAS.Mild.mass_base
#print axioms EAS.Mild.mass_norm
#print axioms EAS.Mild.force_exists