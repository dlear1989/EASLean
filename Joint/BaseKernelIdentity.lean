/- Adapted from the Open Math OS audit of 5f2c2fe, bridges/TransportIdentityBridge.lean. -/
import BaseKernelYoung

open MeasureTheory Filter
open scoped Convolution ENNReal

namespace EAS.TransportIdentity
noncomputable section

local notation "Pt" => EAS.MixedSobolev.Point
open EAS.HomogeneousInterpolation EAS.KernelYoung

variable {n : ℕ} [NeZero n] {σ B V : ℝ}

/-- The full singular kernel applied to a bounded vector multiple of an integrable
vector field is integrable, using the submitted smooth near/far split. -/
theorem integrable_fullKernel_smul_of_bdd {ρ : Pt n → ℝ} {u : Pt n → Pt n}
    (hi : Integrable ρ volume) (hr : Continuous ρ) (hb : ∀ x, ‖ρ x‖ ≤ B)
    (hu : Continuous u) (hv : ∀ x, ‖u x‖ ≤ V)
    (hs : 0 ≤ σ) (hd : σ < (n : ℝ)) (x : Pt n) :
    Integrable (fun y => fullKernel σ (x - y) • (ρ y • u y)) volume := by
  let N : Pt n → ℝ := smoothNear (n := n) σ
  let F : Pt n → ℝ := smoothFar (n := n) σ
  have hf : Integrable (fun y => ρ y • u y) volume :=
    rho_smul_u_integrable hi hu hv
  have hfm : AEStronglyMeasurable (fun y => ρ y • u y) volume :=
    (hr.smul hu).aestronglyMeasurable
  have hB : 0 ≤ B := (norm_nonneg (ρ 0)).trans (hb 0)
  have hbound : ∀ y, ‖ρ y • u y‖ ≤ B * V := by
    intro y
    rw [norm_smul]
    exact mul_le_mul (hb y) (hv y) (norm_nonneg _) hB
  have hn : Integrable (fun y => N (x - y) • (ρ y • u y)) volume := by
    have hN := (smoothNear_integrable (n := n) hs hd).1.comp_sub_left x
    exact hN.smul_bdd (B * V) hfm (Eventually.of_forall hbound)
  have hfar : Integrable (fun y => F (x - y) • (ρ y • u y)) volume := by
    have hF : AEStronglyMeasurable (fun y => F (x - y)) volume :=
      (far_smooth σ).continuous.measurable.comp (measurable_const.sub measurable_id) |>.aestronglyMeasurable
    apply hf.bdd_smul 1 hF
    filter_upwards with y
    simpa using smoothFar_bound hs (x - y)
  have hsum := hn.add hfar
  apply hsum.congr
  filter_upwards with y
  have hk := fullKernel_eq_near_add_far (n := n) σ (x - y)
  change N (x - y) • (ρ y • u y) + F (x - y) • (ρ y • u y) =
    fullKernel σ (x - y) • (ρ y • u y)
  rw [hk, add_smul]

/-- The full singular kernel times an integrable bounded density is integrable. -/
theorem integrable_fullKernel_density {ρ : Pt n → ℝ}
    (hi : Integrable ρ volume) (hr : Continuous ρ) (hb : ∀ x, ‖ρ x‖ ≤ B)
    (hs : 0 ≤ σ) (hd : σ < (n : ℝ)) (x : Pt n) :
    Integrable (fun y => fullKernel σ (x - y) * ρ y) volume := by
  let N : Pt n → ℝ := smoothNear (n := n) σ
  let F : Pt n → ℝ := smoothFar (n := n) σ
  have hn : Integrable (fun y => N (x - y) * ρ y) volume := by
    have hN := (smoothNear_integrable (n := n) hs hd).1.comp_sub_left x
    exact hN.smul_bdd B hr.aestronglyMeasurable (Eventually.of_forall hb)
  have hfar : Integrable (fun y => F (x - y) * ρ y) volume := by
    have hF : AEStronglyMeasurable (fun y => F (x - y)) volume :=
      (far_smooth σ).continuous.measurable.comp (measurable_const.sub measurable_id) |>.aestronglyMeasurable
    apply hi.bdd_smul 1 hF
    filter_upwards with y
    simpa using smoothFar_bound hs (x - y)
  have hsum := hn.add hfar
  apply hsum.congr
  filter_upwards with y
  have hk := fullKernel_eq_near_add_far (n := n) σ (x - y)
  change N (x - y) * ρ y + F (x - y) * ρ y = fullKernel σ (x - y) * ρ y
  rw [hk, add_mul]

/-- Reviewer-added export of the displayed convolution form of alignment. -/
theorem physicalAlignment_eq_kernelVecConv_sub {ρ : Pt n → ℝ} {u : Pt n → Pt n}
    (hi : Integrable ρ volume) (hr : Continuous ρ) (hb : ∀ x, ‖ρ x‖ ≤ B)
    (hu : Continuous u) (hv : ∀ x, ‖u x‖ ≤ V)
    (hs : 0 ≤ σ) (hd : σ < (n : ℝ)) :
    physicalAlignment σ ρ u = fun x =>
      kernelVecConv σ (fun y => ρ y • u y) x - (kernelScalarConv σ ρ x) • u x := by
  funext x
  have hf : Integrable (fun y => fullKernel σ (x - y) • (ρ y • u y)) volume :=
    integrable_fullKernel_smul_of_bdd hi hr hb hu hv hs hd x
  have hg : Integrable (fun y => fullKernel σ (x - y) * ρ y) volume :=
    integrable_fullKernel_density hi hr hb hs hd x
  unfold physicalAlignment kernelVecConv kernelScalarConv
  rw [← integral_smul_const, ← integral_sub hf (hg.smul_const (u x))]
  apply integral_congr_ae
  filter_upwards with y
  simp [alignmentIntegrand, fullKernel, smul_sub, smul_smul]

end
end EAS.TransportIdentity

#print axioms EAS.TransportIdentity.integrable_fullKernel_smul_of_bdd
#print axioms EAS.TransportIdentity.integrable_fullKernel_density
#print axioms EAS.TransportIdentity.physicalAlignment_eq_kernelVecConv_sub
