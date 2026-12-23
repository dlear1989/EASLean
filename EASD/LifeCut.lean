import EASD.LifeAccum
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
structure TimeTransport (T : ℝ) (q D : ℝ → Pt n → ℝ) (u : ℝ → Pt n → Pt n)
    (M : ℝ) (N L C : ℝ → ℝ) : Prop where
  joint : Continuous q.uncurry
  rate : Continuous D.uncurry
  space : ∀ t, ContDiff ℝ 1 (q t)
  vel : ∀ t, ContDiff ℝ 1 (u t)
  time : ∀ t ∈ Ioo (0:ℝ) T, ∀ x, HasDerivAt (fun s => q s x) (D t x) t
  speed : ∀ t x, ‖u t x‖ ≤ M
  div : ∀ t x, ‖PDE.divergence (u t) x‖ ≤ L t
  mass : ∀ t, Integrable (q t) ∧ (∫ x, ‖q t x‖) ≤ N t
  src : ∀ t, ∃ G : Pt n → ℝ, Integrable G ∧ (∫ x, G x) ≤ C t ∧
    ∀ x, ‖D t x - driftR (q t) (u t) x‖ ≤ G x

variable {q D : ℝ → Pt n → ℝ} {u : ℝ → Pt n → Pt n} {M : ℝ} {N L C : ℝ → ℝ}
    (a : TimeTransport T q D u M N L C)
include a in
theorem TimeTransport.cut {δ : ℝ} (hδ : 0 < δ)
    {ζ : Pt n → ℝ} (hz : ContDiff ℝ 1 ζ) (hc : HasCompactSupport ζ)
    (hz1 : ∀ x, ‖ζ x‖ ≤ 1) {K : ℝ} (hk : ∀ x, ‖fderiv ℝ ζ x‖ ≤ K) 
    {g : ℝ → ℝ} (hg : Continuous g) (hr : ∀ s, C s+(2*L s+K*M)*N s ≤ g s) :
    ∀ t ∈ Icc (0:ℝ) T, (∫ x, ζ x * soft δ (q t x)) ≤
      (∫ x, ζ x * soft δ (q 0 x)) + accum g t := by
  let f := fun t x => soft δ (q t x)
  let d := fun t x => softD δ (q t x) * D t x
  have hf : Continuous f.uncurry := (soft_reg hδ).continuous.comp a.joint
  have hd : Continuous d.uncurry := ((softD_cont hδ).comp a.joint).mul a.rate
  have ht (s) (hs : s ∈ Ioo (0:ℝ) T) :
      HasDerivAt (fun t => ∫ x, ζ x * f t x) (∫ x, ζ x * d s x) s := by
    apply density_cutoff_hasDerivAt_integral (D:=d) isOpen_Ioo hz.continuous hc
      hf.continuousOn hd.continuousOn _ hs
    intro t h x
    exact (soft_deriv hδ _).comp t (a.time t h x)
  have hM := (norm_nonneg _).trans (a.speed 0 0)
  have hK := (norm_nonneg _).trans (hk 0)
  intro t j
  refine compare_accum (f:=fun r => ∫ x, ζ x * f r x) ?_ hg ht ?_ j
  · apply continuousOn_integral_of_compact_support (f:=fun t x => ζ x * f t x) hc
    · exact ((hz.continuous.comp continuous_snd).mul hf).continuousOn
    · intro r x _ hx
      rw [image_eq_zero_of_notMem_tsupport hx,zero_mul]
  · intro s _
    have hL := (norm_nonneg _).trans (a.div s 0)
    obtain ⟨G,hg',hc',he⟩ := a.src s
    have hh : Continuous (D s) := a.rate.comp (continuous_const.prodMk continuous_id)
    apply (le_abs_self _).trans
    exact (soft_cut hδ (a.space s) (a.vel s) hh hz hc (a.mass s).1 hg' (a.div s)
      (a.speed s) hk hz1 he).trans ((add_le_add hc'
        (mul_le_mul_of_nonneg_left (a.mass s).2 (by positivity))).trans (hr s))

end
end EAS.Mild
#print axioms EAS.Mild.TimeTransport.cut

