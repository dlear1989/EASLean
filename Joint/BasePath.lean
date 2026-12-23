import BaseYoung
import BaseContinuous
import EASD.InteriorExtend
import EASD.InteriorForce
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
set_option maxHeartbeats 1200000
variable {n k m : ℕ} {t : ℝ}
open scoped Convolution

open scoped NNReal
variable {T : ℝ}

variable [NeZero n] {σ S L : ℝ} {Z : StateSpace n (k+1)}
    (hk : (n : ℝ) < 2 * k) (hs : 0 < σ) (hd : σ < n)

open scoped BoundedContinuousFunction
variable (c : InteriorPath σ Z T)
include hk hs hd

omit hk hs hd [NeZero n] in
theorem density_two (R : DensitySpace n (k+1)) (r : Pt n → ℝ)
    (he : ⇑(massClass R) =ᵐ[volume] r) :
    eLpNorm r 2 volume ≤ ENNReal.ofReal ‖R‖ := by
  let W := densityHGraphCLM R
  let f := W.val (baseIndex n (k+1))
  have hh : ‖f‖ ≤ ‖R‖ := by
    apply (PiLp.norm_apply_le W.val (baseIndex n (k+1))).trans
    change ‖densityHGraphCLM R‖ ≤ _
    rw [norm_densityHGraph]
    exact norm_fst_le R.val
  have h := ENNReal.ofReal_le_ofReal hh
  rw [Lp.norm_def,ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)] at h
  have e : (f : Pt n → ℝ) =ᵐ[volume] r := (mass_base R).symm.trans he
  rw [← eLpNorm_congr_ae e]
  simpa only [domainMeasure,Measure.restrict_univ] using h

theorem state_base_force (Z' : StateSpace n (k+1)) (r : Pt n → ℝ) (v : Pt n → Pt n)
    (er : ⇑(massClass Z'.1) =ᵐ[volume] r) (ev : ⇑Z'.2.val.1 =ᵐ[volume] v)
    (cr : Continuous r) (cv : Continuous v) (ca : Continuous (physicalAlignment σ r v))
    (L : ℝ) (hl : ‖Z'‖ ≤ L) :
    eLpNorm (physicalAlignment σ r v) 2 volume ≤ baseCap n σ L (ENNReal.ofReal L) := by
  have hr : ‖Z'.1‖ ≤ L := (norm_fst_le Z').trans hl
  have he := (mass_base Z'.1).symm.trans er
  have hb := continuous_class_bound _ cr
    ((sobolevBoundedBaseCLM_ae (orderBound hk) (densityHGraphCLM Z'.1)).trans he)
  have hv (x) : ‖v x‖ ≤ L :=
    (continuous_class_bound Z'.2.val.1 cv ev x).trans
      ((norm_fst_le Z'.2.val).trans ((norm_snd_le Z').trans hl))
  have hm := ENNReal.ofReal_le_ofReal ((mass_norm Z'.1).trans hr)
  rw [Lp.norm_def,ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _),eLpNorm_congr_ae er] at hm
  exact alignment_base_bound hs hd (density_L1_representative _ r er).1 cr hb cv hv ca hm
    ((density_two Z'.1 r er).trans (ENNReal.ofReal_le_ofReal hr))

theorem InteriorPath.base_force (ht : (n:ℝ) < 2*σ) :
    ∃ M : ℝ≥0∞, M < ⊤ ∧ ∀ t ∈ Icc (0:ℝ) T,
      eLpNorm (physicalAlignment σ (c.R t) (c.V t)) 2 volume ≤ M := by
  refine ⟨baseCap n σ ‖c.W‖ (ENNReal.ofReal ‖c.W‖),
    baseCap_finite hs hd ht ‖c.W‖ (ENNReal.ofReal_lt_top (r:=‖c.W‖)),?_⟩
  intro t j
  let s : Icc (0:ℝ) T := ⟨t,j⟩
  have ha : Continuous (physicalAlignment σ (c.R t) (c.V t)) :=
    alignment_continuous (orderBound hk) hs hd (c.W s) (c.reg t).1.continuous (c.reps s).1
      (c.reg t).2.continuous (c.reps s).2
  exact state_base_force hk hs hd (c.W s) (c.R t) (c.V t) (c.reps s).1 (c.reps s).2
    (c.reg t).1.continuous (c.reg t).2.continuous ha _ (c.W.norm_coe_le_norm s)
omit hk hs hd [NeZero n] in
theorem continuous_velocity_from_equation {v a : ℝ → Pt n → Pt n}
    (hv : Continuous v.uncurry) (ha : Continuous a.uncurry)
    {M : ℝ≥0∞} (hm : M < ⊤) (hb : ∀ t ∈ Icc 0 T, eLpNorm (a t) 2 volume ≤ M)
    {L : ℝ} (hL : 0 ≤ L)
    (hD : ∀ t ∈ Icc 0 T, ∀ x, ‖fderiv ℝ (v t) x‖ ≤ L)
    (hdv : ∀ s ∈ Ioo 0 T, ∀ x, HasDerivAt (fun t => v t x)
      (-fderiv ℝ (v s) x (v s x) + a s x) s)
    (h0 : MemLp (v 0) 2 volume) :
    ∃ U : C(Icc (0:ℝ) T,Lp (Pt n) 2 (volume : Measure (Pt n))),
      ∀ s, ⇑(U s) =ᵐ[volume] v s := by
  have hA := source_energy (a:=a) ha hm hb
  have hG := (((memLp_two_iff_integrable_sq_norm h0.aestronglyMeasurable).mp h0).add hA).const_mul
    (Real.exp ((2*L+1)*T))
  apply path_of_majorant v hv hG
  intro t j x
  have hx : Continuous (fun t : ℝ => (t,x)) := continuous_id.prodMk continuous_const
  exact point_energy (D:=fun s => fderiv ℝ (v s) x) (v:=fun s => v s x)
    (a:=fun s => a s x) hL (hv.comp hx) (ha.comp hx) (fun s h => hD s h x)
    (fun s h => hdv s h x) j



/-- Propagation on the original solution, with no smallness or decay
hypothesis beyond square integrability of its initial velocity. -/
theorem InteriorPath.velocity_L2 (ht : (n:ℝ) < 2*σ)
    (hi : MemLp (Z.2.val.1 : Pt n → Pt n) 2 volume) :
    ∃ U : C(Icc (0:ℝ) T,Lp (Pt n) 2 (volume : Measure (Pt n))),
      ∀ s, ⇑(U s) =ᵐ[volume] c.vel s := by
  obtain ⟨M,hm,hb⟩ := c.base_force hk hs hd ht
  let A := fun s => physicalAlignment σ (c.R s) (c.V s)
  have ha : Continuous A.uncurry := c.force_joint hk hs hd
  obtain ⟨B,hB,hD⟩ := vel_uniform_embedding hk
  let L := B * ‖c.W‖
  have hL : 0 ≤ L := mul_nonneg hB ((norm_nonneg (c.W ⟨0,left_mem_Icc.mpr c.positive.le⟩)).trans (c.W.norm_coe_le_norm _))
  have h0 : MemLp (c.V 0) 2 volume := by
    have e := (c.reps ⟨0,left_mem_Icc.mpr c.positive.le⟩).2
    rw [c.initial] at e
    exact hi.ae_eq e
  have hh (s) (j : s ∈ Icc (0:ℝ) T) (x) : ‖fderiv ℝ (c.V s) x‖ ≤ L := by
    let z : Icc (0:ℝ) T := ⟨s,j⟩
    have hu : ‖(c.W z).2‖ ≤ ‖c.W‖ := (norm_snd_le (c.W z)).trans (c.W.norm_coe_le_norm z)
    exact (hD (c.W z).2 (c.V s) (c.reg s).2 (c.reps z).2 x).1.trans
      (mul_le_mul_of_nonneg_left hu hB)
  obtain ⟨U,hU⟩ := continuous_velocity_from_equation (v:=c.V) (a:=A) (T:=T)
    (c.joint hk).2.1 ha hm hb hL hh c.interior.velocity h0
  refine ⟨U,fun s => ?_⟩
  have he : c.V s = c.vel s := by
    unfold InteriorPath.V
    rw [pin_eq c.positive.le s.property]
  rw [← he]
  exact hU s

end
end EAS.Mild
#print axioms EAS.Mild.InteriorPath.base_force
#print axioms EAS.Mild.InteriorPath.velocity_L2
