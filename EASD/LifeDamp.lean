import EASD.LifeJetCont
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

def accum (g : ℝ → ℝ) (t : ℝ) := ∫ z in (0:ℝ)..t, g z

theorem accum_dt {g : ℝ → ℝ} (hg : Continuous g) (t : ℝ) :
    HasDerivAt (accum g) (g t) t :=
  intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
    (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt

theorem accum_cont {g : ℝ → ℝ} (hg : Continuous g) : Continuous (accum g) :=
  continuous_iff_continuousAt.mpr fun t => (accum_dt hg t).continuousAt

theorem accum_pos {g : ℝ → ℝ} (hg : ∀ s, 0 ≤ g s) (ht : 0 ≤ t) : 0 ≤ accum g t :=
  intervalIntegral.integral_nonneg ht (fun s _ => hg s)

theorem damp_transport {r : ℝ → Pt n → ℝ} {u : ℝ → Pt n → Pt n}
    {g : ℝ → ℝ} {B U M : ℝ}
    (hg : Continuous g) (hg0 : ∀ t, 0 ≤ g t) (hB : 0 ≤ B)
    (hr : Continuous r.uncurry)
    (hi : ∀ x, r 0 x ≤ B)
    (hb : ∀ t ∈ Icc (0:ℝ) T, ∀ x, |r t x| ≤ M)
    (hu : ∀ t ∈ Ioo (0:ℝ) T, ∀ x, ‖u t x‖ ≤ U)
    (hx : ∀ t ∈ Ioo (0:ℝ) T, Differentiable ℝ (r t))
    (ht : ∀ t ∈ Ioo (0:ℝ) T, ∀ x, HasDerivAt (fun s => r s x) (rhoRate r u t x) t)
    (hd : ∀ t ∈ Ioo (0:ℝ) T, ∀ x, -g t ≤ PDE.divergence (u t) x)
    (a : ℝ) (ha : a ∈ Icc (0:ℝ) T) (y : Pt n) :
    r a y ≤ B*Real.exp (accum g a) := by
  let w := fun t => Real.exp (-accum g t)
  let v := fun t x => w t * r t x
  have hw : Continuous w := Real.continuous_exp.comp (accum_cont hg).neg
  have hp (s) : 0 < w s := Real.exp_pos _
  have hv : Continuous v.uncurry := (hw.comp continuous_fst).mul hr
  have hh : v a y ≤ B := by
    refine first_interior (v:=v) (M:=M) (U:=U) hB hv.continuousOn ?_ ?_ ?_ a ha y
    · intro t j x
      have hw1 : w t ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (accum_pos hg0 j.1))
      exact (mul_le_mul_of_nonneg_left (le_abs_self _) (hp t).le).trans
        ((mul_le_of_le_one_left (abs_nonneg _) hw1).trans (hb t j x))
    · intro x
      simpa [v,w,accum] using hi x
    · intro t j x h
      have h1 := ((accum_dt hg t).neg.exp).mul (ht t j x)
      have h2 := (hx t j x).hasFDerivAt.const_mul (w t)
      refine ⟨h2.differentiableAt,h1.differentiableAt,fun _ _ => ⟨u t x,hu t j x,?_⟩⟩
      change HasDerivAt (fun s => v s x) (w t * -g t * r t x + w t * rhoRate r u t x) t at h1
      rw [h1.deriv]
      unfold v
      rw [h2.fderiv]
      simp only [smul_apply,smul_eq_mul,rhoRate,driftR]
      have h3 : 0 ≤ w t * r t x := hB.trans h.le
      linarith only [mul_le_mul_of_nonneg_left (hd t j x) h3]
  unfold v w at hh
  rw [Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _),mul_comm] at hh
  exact hh

end
end EAS.Mild
#print axioms EAS.Mild.accum_dt
#print axioms EAS.Mild.accum_cont
#print axioms EAS.Mild.accum_pos
#print axioms EAS.Mild.damp_transport

