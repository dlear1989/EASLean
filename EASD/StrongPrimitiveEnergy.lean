import EASD.StrongPrimitive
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
    {u : Path (StateSpace n (k+1)) T} {v : Path (StateSpace n (k+1)) T}

variable {Z : StateSpace n (k+1)} {hk : (n : ℝ) < 2 * k} {hs : 0 < σ} {hd : σ < n}
  {μ : Mollifier n} (b : TimedFamily hk hs hd μ Z)

variable {b : TimedFamily hk hs hd μ Z} (p : LocalExtraction b)

variable {p : LocalExtraction b} (w : BoundedLimit p)
open scoped NNReal

open scoped InnerProductSpace
open TopologicalSpace PDE.Analysis.WeakCompactness
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [SeparableSpace H] {f d : ℝ → H} {M : ℝ}

omit [CompleteSpace H] in
theorem primitive_cont (hc : Continuous (fun t => toWeakSpace ℝ H (d t))) (hb : ∀ t, ‖d t‖ ≤ M)
    (hp : ∀ t ∈ Icc (0:ℝ) T, f t - f 0 = ∫ r in (0:ℝ)..t, d r) :
    ContinuousOn f (Icc (0:ℝ) T) := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hb 0)
  have hl : LipschitzOnWith ⟨M,hM⟩ f (Icc (0:ℝ) T) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [dist_eq_norm,Real.dist_eq]
    exact primitive_lip hc hb hp hy hx
  exact hl.continuousOn

theorem primitive_eval_deriv (hc : Continuous (fun t => toWeakSpace ℝ H (d t))) (hb : ∀ t, ‖d t‖ ≤ M)
    (hp : ∀ t ∈ Icc (0:ℝ) T, f t - f 0 = ∫ r in (0:ℝ)..t, d r)
    {s : ℝ} (hs : s ∈ Ioo (0:ℝ) T) (L : H →L[ℝ] ℝ) :
    HasDerivAt (fun r => L (f r)) (L (d s)) s := by
  have h := weak_eval hc L
  have hu := intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable 0 s)
    (h.stronglyMeasurableAtFilter _ _) h.continuousAt
  apply (hu.add_const (L (f 0))).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
  rw [L.intervalIntegral_comp_comm (weak_interval hc hb 0 t),← hp t (Ioo_subset_Icc_self ht),
    map_sub,sub_add_cancel]

theorem primitive_energy_deriv (hc : Continuous (fun t => toWeakSpace ℝ H (d t))) (hb : ∀ t, ‖d t‖ ≤ M)
    (hp : ∀ t ∈ Icc (0:ℝ) T, f t - f 0 = ∫ r in (0:ℝ)..t, d r)
    {s : ℝ} (hs : s ∈ Ioo (0:ℝ) T) :
    HasDerivAt (fun t => ‖f t‖ ^ 2) (2 * ⟪d s,f s⟫_ℝ) s := by
  have hu := mem_of_superset (isOpen_Ioo.mem_nhds hs) Ioo_subset_Icc_self
  apply energy_deriv (M:=M) ((primitive_cont hc hb hp).continuousAt hu)
  · filter_upwards [mem_nhdsWithin_of_mem_nhds hu, self_mem_nhdsWithin] with t ht hn
    have hne : t ≠ s := hn
    rw [slope_def_module,norm_smul,norm_inv,Real.norm_eq_abs,inv_mul_le_iff₀
      (abs_pos.mpr (sub_ne_zero.mpr hne)),mul_comm]
    exact primitive_lip hc hb hp (Ioo_subset_Icc_self hs) ht
  · have hh := primitive_eval_deriv hc hb hp hs (innerSL ℝ (f s))
    simpa only [innerSL_apply_apply,real_inner_comm (f s)] using hh

end
end EAS.Mild
#print axioms EAS.Mild.primitive_cont
#print axioms EAS.Mild.primitive_eval_deriv
#print axioms EAS.Mild.primitive_energy_deriv

