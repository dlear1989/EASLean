import EASD.HighRestart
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

variable [NeZero n] {σ S L : ℝ} {Z : StateSpace n (k+1)}
    (hk : (n : ℝ) < 2 * k) (hs : 0 < σ) (hd : σ < n)

include hk hs hd
theorem quad_blowup_of_integrable (hp : NonnegativeData Z)
    (hL : IsLUB (lifetimes σ Z) L) (hi : IntegrableOn (lifeG σ Z) (Ico 0 L)) :
    Tendsto (fun t => quad (lifeState σ Z t)) (𝓝[<] L) atTop := by
  have he := high_blowup_of_integrable hk hs hd hp hL hi
  refine tendsto_atTop.2 fun A => ?_
  filter_upwards [he.eventually (eventually_ge_atTop (3*A+1))] with t ht
  change 3*A+1 ≤ highSize (lifeState σ Z t) at ht
  change A ≤ quad (lifeState σ Z t)
  nlinarith [high_sq_le_quad (lifeState σ Z t),sq_nonneg (highSize (lifeState σ Z t)-1)]

theorem continuation_nonintegrable
    (hp : NonnegativeData Z) (hL : IsLUB (lifetimes σ Z) L) :
    ¬ IntegrableOn (lifeG σ Z) (Ico 0 L) := by
  intro hi
  obtain ⟨B,hB,hb⟩ := finite_integral_coeff hk hs hd hL hp hi
  obtain ⟨K,hK,hh⟩ := global_quad_growth hk hs hd hB
  have he := quad_blowup_of_integrable hk hs hd hp hL hi
  obtain ⟨U,hu⟩ := lifetimes_nonempty hk hs hd hp
  have ht := hL.1 hu
  obtain ⟨d⟩ := hu
  have h0 := d.positive.trans_le ht
  have ha := he.eventually (eventually_gt_atTop (quad Z * Real.exp (K*L)))
  have hx : ∀ᶠ t in 𝓝[<] L, t < L := self_mem_nhdsWithin
  have hy : ∀ᶠ t in 𝓝[<] L, 0 < t := mem_nhdsWithin_of_mem_nhds (lt_mem_nhds h0)
  obtain ⟨t,hg,hj,hs'⟩ := (ha.and (hx.and hy)).exists
  obtain ⟨T,ht',⟨c⟩⟩ := below_lifetime hL hj
  have j : t ∈ Icc (0:ℝ) T := ⟨le_of_lt hs',ht'.le⟩
  change quad Z * Real.exp (K*L) < quad (lifeState σ Z t) at hg
  rw [lifeState_eq hk hs hd c j] at hg
  exact (not_le.mpr hg) ((hh hp c (hb c) ⟨t,j⟩).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (le_of_lt hj) hK)) (quad_pos Z)))

theorem continuation_integral
    (hp : NonnegativeData Z) (hL : IsLUB (lifetimes σ Z) L) :
    (∫⁻ t in Ico (0:ℝ) L, ENNReal.ofReal (lifeG σ Z t)) = ⊤ := by
  by_contra he
  apply continuation_nonintegrable hk hs hd hp hL
  refine ⟨(lifeG_interior hk hs hd hL).aestronglyMeasurable measurableSet_Ico,?_⟩
  have hh : ∀ᵐ t ∂volume.restrict (Ico (0:ℝ) L), 0 ≤ lifeG σ Z t := by
    filter_upwards [ae_restrict_mem measurableSet_Ico] with t j
    obtain ⟨T,ht,⟨c⟩⟩ := below_lifetime hL j.2
    rw [lifeG_eq hk hs hd c ⟨j.1,ht.le⟩]
    exact (c.jet_pos hk t).1
  unfold HasFiniteIntegral
  apply lt_top_iff_ne_top.mpr
  rw [lintegral_congr_ae (hh.mono fun t ht => show ‖lifeG σ Z t‖ₑ =
    ENNReal.ofReal (lifeG σ Z t) by rw [Real.eNorm_eq_ofReal ht])]
  exact he

end
end EAS.Mild
#print axioms EAS.Mild.quad_blowup_of_integrable
#print axioms EAS.Mild.continuation_nonintegrable
#print axioms EAS.Mild.continuation_integral

