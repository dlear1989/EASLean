/- Adapted from the Open Math OS audit of 5f2c2fe, bridges/bridge_kernel_young.lean. -/
import BaseYoung
import PDE.Analysis.Integration.ConvolutionL2
open MeasureTheory Filter
open scoped Convolution ENNReal
namespace EAS.KernelYoung
noncomputable section

local notation "Pt" => EAS.MixedSobolev.Point

def fullKernel {n : ℕ} (σ : ℝ) (z : Pt n) : ℝ := ‖z‖ ^ (-σ)

theorem fullKernel_eq_near_add_far {n : ℕ} (σ : ℝ) (z : Pt n) :
    fullKernel σ z =
      EAS.HomogeneousInterpolation.smoothNear (n := n) σ z +
        EAS.HomogeneousInterpolation.smoothFar (n := n) σ z := by
  unfold fullKernel EAS.HomogeneousInterpolation.smoothNear
    EAS.HomogeneousInterpolation.smoothFar
  ring

theorem memLp_fullKernel_convolution_two {n : ℕ} [NeZero n] {σ : ℝ}
    (hs : 0 < σ) (hd : σ < (n : ℝ)) (ht : (n : ℝ) < 2 * σ)
    {f : Pt n → ℝ} (hf1 : Integrable f volume) (hf2 : MemLp f 2 volume) :
    MemLp (fullKernel (n := n) σ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) 2 volume := by
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  let N : Pt n → ℝ := EAS.HomogeneousInterpolation.smoothNear (n := n) σ
  let F : Pt n → ℝ := EAS.HomogeneousInterpolation.smoothFar (n := n) σ
  have hN : Integrable N volume := (EAS.HomogeneousInterpolation.smoothNear_integrable (n := n) hs.le hd).1
  have hF : MemLp F 2 volume := by
    change MemLp (EAS.HomogeneousInterpolation.smoothFar (n := n) σ) 2 volume
    exact EAS.HomogeneousInterpolation.far_derivative_L2 (n := n) (σ := σ) []
      (by simpa using ht)
  have hNF : MemLp (N ⋆[L, volume] f) 2 volume := by
    simpa [L, N] using PDE.Analysis.memLp_convolution_two (n := n) (k := N) (f := f) hN hf2
  have hfF : MemLp (f ⋆[L, volume] F) 2 volume := by
    simpa [L, F] using PDE.Analysis.memLp_convolution_two (n := n) (k := f) (f := F) hf1 hF
  have hLflip : L.flip = L := by
    ext
    simp [L]
  have hFN : MemLp (F ⋆[L, volume] f) 2 volume := by
    have he : F ⋆[L, volume] f = f ⋆[L, volume] F := by
      have h := convolution_flip (L := L) (f := F) (g := f) (μ := volume)
      -- h : f ⋆[L.flip, volume] F = F ⋆[L, volume] f
      rw [hLflip] at h
      exact h.symm
    exact he ▸ hfF
  have hsum : MemLp ((N ⋆[L, volume] f) + (F ⋆[L, volume] f)) 2 volume := hNF.add hFN
  have haeN : ∀ᵐ x ∂(volume : Measure (Pt n)), ConvolutionExistsAt N f x L volume := by
    simpa [L, N] using PDE.Analysis.ae_convolutionExistsAt_of_integrable_memLp_two (n := n) (k := N) (f := f) hN hf2
  have haeF0 : ∀ᵐ x ∂(volume : Measure (Pt n)), ConvolutionExistsAt f F x L volume := by
    simpa [L, F] using PDE.Analysis.ae_convolutionExistsAt_of_integrable_memLp_two (n := n) (k := f) (f := F) hf1 hF
  have hae : (fullKernel (n := n) σ ⋆[L, volume] f) =ᵐ[volume]
      ((N ⋆[L, volume] f) + (F ⋆[L, volume] f)) := by
    filter_upwards [haeN, haeF0] with x hxN hxF0
    have hxF : ConvolutionExistsAt F f x L volume := by
      have hflip := convolutionExistsAt_flip (L := L) (f := f) (g := F) (x := x) (μ := volume)
      rw [hLflip] at hflip
      exact hflip.mpr hxF0
    have hEq : fullKernel (n := n) σ = N + F := by
      funext z
      exact fullKernel_eq_near_add_far (n := n) σ z
    rw [hEq]
    exact hxN.add_distrib hxF
  exact hsum.ae_eq hae.symm
end
end EAS.KernelYoung

namespace EAS.KernelYoung
noncomputable section
local notation "Pt" => EAS.MixedSobolev.Point

open MeasureTheory Filter
open scoped ENNReal

theorem rho_smul_u_integrable {n : ℕ} {ρ : Pt n → ℝ} {u : Pt n → Pt n} {V : ℝ}
    (hi : Integrable ρ volume) (hu : Continuous u) (hv : ∀ x, ‖u x‖ ≤ V) :
    Integrable (fun y => ρ y • u y) volume := by
  have hV : 0 ≤ V := (norm_nonneg (u 0)).trans (hv 0)
  exact hi.smul_bdd V hu.aestronglyMeasurable (Filter.Eventually.of_forall hv)

theorem rho_smul_u_memLp_two {n : ℕ} {ρ : Pt n → ℝ} {u : Pt n → Pt n} {V : ℝ}
    (hρ2 : MemLp ρ 2 volume) (hu : Continuous u) (hv : ∀ x, ‖u x‖ ≤ V) :
    MemLp (fun y => ρ y • u y) 2 volume := by
  have hV : 0 ≤ V := (norm_nonneg (u 0)).trans (hv 0)
  have huTop : MemLp u ∞ volume :=
    memLp_top_of_bound hu.aestronglyMeasurable V (Filter.Eventually.of_forall hv)
  exact hρ2.smul (r := 2) huTop
end
end EAS.KernelYoung

namespace EAS.KernelYoung
noncomputable section
local notation "Pt" => EAS.MixedSobolev.Point

open MeasureTheory Filter
open scoped Convolution ENNReal

def kernelScalarConv {n : ℕ} (σ : ℝ) (f : Pt n → ℝ) (x : Pt n) : ℝ :=
  ∫ y, fullKernel (n := n) σ (x - y) * f y

def kernelVecConv {n : ℕ} (σ : ℝ) (f : Pt n → Pt n) (x : Pt n) : Pt n :=
  ∫ y, fullKernel (n := n) σ (x - y) • f y

theorem memLp_kernelScalarConv_two {n : ℕ} [NeZero n] {σ : ℝ}
    (hs : 0 < σ) (hd : σ < (n : ℝ)) (ht : (n : ℝ) < 2 * σ)
    {f : Pt n → ℝ} (hf1 : Integrable f volume) (hf2 : MemLp f 2 volume) :
    MemLp (kernelScalarConv (n := n) σ f) 2 volume := by
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  have h := memLp_fullKernel_convolution_two (n := n) hs hd ht hf1 hf2
  apply h.ae_eq
  filter_upwards with x
  rw [convolution_eq_swap]
  simp [kernelScalarConv]

theorem memLp_kernelVecConv_two {n : ℕ} [NeZero n] {σ : ℝ}
    (hs : 0 < σ) (hd : σ < (n : ℝ)) (ht : (n : ℝ) < 2 * σ)
    {f : Pt n → Pt n} (hf1 : Integrable f volume) (hf2 : MemLp f 2 volume) :
    MemLp (kernelVecConv (n := n) σ f) 2 volume := by
  let N : Pt n → ℝ := EAS.HomogeneousInterpolation.smoothNear (n := n) σ
  let F : Pt n → ℝ := EAS.HomogeneousInterpolation.smoothFar (n := n) σ
  have hN : Integrable N volume :=
    (EAS.HomogeneousInterpolation.smoothNear_integrable (n := n) hs.le hd).1
  have hF : MemLp F 2 volume := by
    change MemLp (EAS.HomogeneousInterpolation.smoothFar (n := n) σ) 2 volume
    exact EAS.HomogeneousInterpolation.far_derivative_L2 (n := n) (σ := σ) []
      (by simpa using ht)
  have hcoordInt : ∀ᵐ x ∂(volume : Measure (Pt n)), ∀ j : Fin n,
      Integrable (fun y => fullKernel (n := n) σ (x - y) * (f y).ofLp j) volume := by
    apply MeasureTheory.ae_all_iff.mpr
    intro j
    have hfj1 : Integrable (fun y => (f y).ofLp j) volume :=
      (MeasureTheory.integrable_piLp_iff.mp hf1) j
    have hfj2 : MemLp (fun y => (f y).ofLp j) 2 volume :=
      (MeasureTheory.MemLp.eval_piLp hf2) j
    have hNex : ∀ᵐ x ∂(volume : Measure (Pt n)),
        ConvolutionExistsAt N (fun y => (f y).ofLp j) x (ContinuousLinearMap.lsmul ℝ ℝ) volume :=
      PDE.Analysis.ae_convolutionExistsAt_of_integrable_memLp_two (n := n)
        (k := N) (f := fun y => (f y).ofLp j) hN hfj2
    have hFex : ∀ᵐ x ∂(volume : Measure (Pt n)),
        ConvolutionExistsAt (fun y => (f y).ofLp j) F x (ContinuousLinearMap.lsmul ℝ ℝ) volume :=
      PDE.Analysis.ae_convolutionExistsAt_of_integrable_memLp_two (n := n)
        (k := fun y => (f y).ofLp j) (f := F) hfj1 hF
    filter_upwards [hNex, hFex] with x hNx hFx
    have hNi : Integrable (fun y => N (x - y) * (f y).ofLp j) volume := by
      have h := hNx.integrable_swap
      simpa [ContinuousLinearMap.lsmul_apply, smul_eq_mul] using h
    have hFi : Integrable (fun y => F (x - y) * (f y).ofLp j) volume := by
      have h := hFx
      have hc : Integrable (fun y => F (x - y) * (f y).ofLp j) volume :=
        h.congr (Filter.Eventually.of_forall fun y => by
          change (f y).ofLp j * F (x - y) = F (x - y) * (f y).ofLp j
          ring)
      exact hc
    have hsum : Integrable (fun y => N (x - y) * (f y).ofLp j +
        F (x - y) * (f y).ofLp j) volume := hNi.add hFi
    apply hsum.congr
    filter_upwards with y
    have hk := fullKernel_eq_near_add_far (n := n) σ (x - y)
    change N (x - y) * (f y).ofLp j + F (x - y) * (f y).ofLp j =
      fullKernel σ (x - y) * (f y).ofLp j
    rw [hk, add_mul]
  apply MeasureTheory.MemLp.of_eval_piLp
  intro j
  have hfj1 : Integrable (fun y => (f y).ofLp j) volume :=
    (MeasureTheory.integrable_piLp_iff.mp hf1) j
  have hfj2 : MemLp (fun y => (f y).ofLp j) 2 volume :=
    (MeasureTheory.MemLp.eval_piLp hf2) j
  have hs_j := memLp_kernelScalarConv_two (n := n) (σ := σ) hs hd ht hfj1 hfj2
  apply hs_j.ae_eq
  filter_upwards [hcoordInt] with x hx
  have hvecInt : Integrable (fun y => fullKernel (n := n) σ (x - y) • f y) volume := by
    rw [MeasureTheory.integrable_piLp_iff]
    intro i
    simpa [PiLp.smul_apply] using hx i
  have heval := MeasureTheory.eval_integral_piLp (μ := (volume : Measure (Pt n)))
    (f := fun y => fullKernel (n := n) σ (x - y) • f y)
    (MeasureTheory.integrable_piLp_iff.mp hvecInt) j
  unfold kernelVecConv
  rw [heval]
  simp [kernelScalarConv, PiLp.smul_apply]
end
end EAS.KernelYoung

namespace EAS.KernelYoung
noncomputable section
local notation "Pt" => EAS.MixedSobolev.Point
open MeasureTheory Filter
open scoped ENNReal

/-- Standalone manuscript claim under BaseYoung's density/velocity hypotheses:
if `ρ` is integrable and bounded in `L²`, and `u` is continuous and bounded,
then the actual singular convolution `K*(ρu)` is in `L²`. -/
theorem memLp_fullKernel_convolution_rho_smul_u_two {n : ℕ} [NeZero n] {σ : ℝ}
    (hs : 0 < σ) (hd : σ < (n : ℝ)) (ht : (n : ℝ) < 2 * σ)
    {ρ : Pt n → ℝ} {u : Pt n → Pt n} {V : ℝ}
    (hi : Integrable ρ volume) (hρ2 : MemLp ρ 2 volume)
    (hu : Continuous u) (hv : ∀ x, ‖u x‖ ≤ V) :
    MemLp (kernelVecConv (n := n) σ (fun y => ρ y • u y)) 2 volume := by
  exact memLp_kernelVecConv_two (n := n) (σ := σ) hs hd ht
    (rho_smul_u_integrable hi hu hv)
    (rho_smul_u_memLp_two hρ2 hu hv)
theorem memLp_fullKernel_convolution_rho_smul_u_of_eLpNorm {n : ℕ} [NeZero n] {σ : ℝ}
    (hs : 0 < σ) (hd : σ < (n : ℝ)) (ht : (n : ℝ) < 2 * σ)
    {ρ : Pt n → ℝ} {u : Pt n → Pt n} {V : ℝ} {M : ℝ≥0∞}
    (hm : M < ⊤) (hi : Integrable ρ volume) (_h1 : eLpNorm ρ 1 volume ≤ M)
    (h2 : eLpNorm ρ 2 volume ≤ M) (hu : Continuous u) (hv : ∀ x, ‖u x‖ ≤ V) :
    MemLp (kernelVecConv (n := n) σ (fun y => ρ y • u y)) 2 volume := by
  have hρ2 : MemLp ρ 2 volume := lt_of_le_of_lt h2 hm
  exact memLp_fullKernel_convolution_rho_smul_u_two (n := n) hs hd ht hi hρ2 hu hv
end
end EAS.KernelYoung

#print axioms EAS.KernelYoung.fullKernel
#print axioms EAS.KernelYoung.fullKernel_eq_near_add_far
#print axioms EAS.KernelYoung.memLp_fullKernel_convolution_two
#print axioms EAS.KernelYoung.rho_smul_u_integrable
#print axioms EAS.KernelYoung.rho_smul_u_memLp_two
#print axioms EAS.KernelYoung.kernelScalarConv
#print axioms EAS.KernelYoung.kernelVecConv
#print axioms EAS.KernelYoung.memLp_kernelScalarConv_two
#print axioms EAS.KernelYoung.memLp_kernelVecConv_two
#print axioms EAS.KernelYoung.memLp_fullKernel_convolution_rho_smul_u_two
#print axioms EAS.KernelYoung.memLp_fullKernel_convolution_rho_smul_u_of_eLpNorm
