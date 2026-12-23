import EASD.StrongSoftCut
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

structure TransportOne (T : ℝ) (q D : ℝ → Pt n → ℝ) (u : ℝ → Pt n → Pt n)
    (M N L C : ℝ) : Prop where
  joint : Continuous q.uncurry
  rate : Continuous D.uncurry
  space : ∀ t, ContDiff ℝ 1 (q t)
  vel : ∀ t, ContDiff ℝ 1 (u t)
  time : ∀ t ∈ Ioo (0:ℝ) T, ∀ x, HasDerivAt (fun s => q s x) (D t x) t
  speed : ∀ t x, ‖u t x‖ ≤ M
  div : ∀ t x, ‖PDE.divergence (u t) x‖ ≤ L
  mass : ∀ t, Integrable (q t) ∧ (∫ x, ‖q t x‖) ≤ N
  src : ∀ t, ∃ G : Pt n → ℝ, Integrable G ∧ (∫ x, G x) ≤ C ∧
    ∀ x, ‖D t x - driftR (q t) (u t) x‖ ≤ G x

variable {q D : ℝ → Pt n → ℝ} {u : ℝ → Pt n → Pt n} {M N L C : ℝ}
    (a : TransportOne T q D u M N L C)
include a in
theorem TransportOne.cut_lip (hT : 0 < T) {δ : ℝ} (hδ : 0 < δ)
    {ζ : Pt n → ℝ} (hz : ContDiff ℝ 1 ζ) (hc : HasCompactSupport ζ)
    (hz1 : ∀ x, ‖ζ x‖ ≤ 1) {K : ℝ} (hk : ∀ x, ‖fderiv ℝ ζ x‖ ≤ K) :
    LipschitzOnWith (Real.toNNReal (C+(2*L+K*M)*N))
      (fun t => ∫ x, ζ x * soft δ (q t x)) (Icc (0:ℝ) T) := by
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
  have hL := (norm_nonneg _).trans (a.div 0 0)
  have hM := (norm_nonneg _).trans (a.speed 0 0)
  have hK := (norm_nonneg _).trans (hk 0)
  have hb (s : ℝ) : ‖∫ x, ζ x * d s x‖ ≤ (Real.toNNReal (C+(2*L+K*M)*N) : ℝ) := by
    obtain ⟨G,hg,hc',he⟩ := a.src s
    have hh : Continuous (D s) := a.rate.comp (continuous_const.prodMk continuous_id)
    exact (soft_cut hδ (a.space s) (a.vel s) hh hz hc (a.mass s).1 hg (a.div s)
      (a.speed s) hk hz1 he).trans ((add_le_add hc'
        (mul_le_mul_of_nonneg_left (a.mass s).2 (by positivity))).trans (Real.le_coe_toNNReal _))
  rw [← closure_Ioo hT.ne]
  apply LipschitzOnWith.closure
  · apply continuousOn_integral_of_compact_support (f:=fun t x => ζ x * f t x) hc
    · exact ((hz.continuous.comp continuous_snd).mul hf).continuousOn
    · intro t x _ hx
      rw [image_eq_zero_of_notMem_tsupport hx,zero_mul]
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rw [dist_eq_norm,dist_eq_norm]
  exact (convex_Ioo (0:ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs => (ht s hs).hasDerivWithinAt) (fun s _ => hb s) hy hx

end
end EAS.Mild
#print axioms EAS.Mild.TransportOne.cut_lip

