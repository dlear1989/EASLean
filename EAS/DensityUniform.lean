import EAS.DensityFlow

namespace EAS

open Set MeasureTheory

/-- Turn a bound on integrated compression into a spatially uniform bound
using surjectivity of the flow at the observation time. -/
theorem density_uniform {X : Type*} {T t M L : ℝ} (ht : t ∈ Icc 0 T)
    (ρ : ℝ → X → ℝ) (flow : ℝ → X → X) (D : X → ℝ → ℝ)
    (honto : Function.Surjective (flow t))
    (hinit : ∀ a, flow 0 a = a) (hM : ∀ a, |ρ 0 a| ≤ M)
    (hc : ∀ a, ContinuousOn (fun s => ρ s (flow s a)) (Icc 0 T))
    (hD : ∀ a, ContinuousOn (D a) (Icc 0 T))
    (hd : ∀ a, ∀ s ∈ Ioo 0 T,
      HasDerivAt (fun z => ρ z (flow z a)) (-D a s * ρ s (flow s a)) s)
    (hL : ∀ a, -(∫ s in (0 : ℝ)..t, D a s) ≤ L) :
    ∀ x, |ρ t x| ≤ M * Real.exp L := by
  intro x
  obtain ⟨a, rfl⟩ := honto x
  have h0 : |ρ 0 (flow 0 a)| ≤ M := by rw [hinit a]; exact hM a
  exact density_flow_bound (hc a) (hD a) (hd a) ht h0 (hL a)

/-- Here U is the velocity gradient bound and C is a dimensional constant. -/
theorem integrated_compression {D U : ℝ → ℝ} {C t L : ℝ}
    (ht : 0 ≤ t) (hC : 0 ≤ C)
    (hd : IntervalIntegrable D volume 0 t)
    (hu : IntervalIntegrable U volume 0 t)
    (hle : ∀ s ∈ Icc 0 t, -D s ≤ C * U s)
    (hL : (∫ s in (0 : ℝ)..t, U s) ≤ L) :
    -(∫ s in (0 : ℝ)..t, D s) ≤ C * L := by
  calc
    _ = ∫ s in (0 : ℝ)..t, -D s := (intervalIntegral.integral_neg).symm
    _ ≤ ∫ s in (0 : ℝ)..t, C * U s :=
      intervalIntegral.integral_mono_on ht hd.neg (hu.const_mul C) hle
    _ = C * ∫ s in (0 : ℝ)..t, U s := by rw [intervalIntegral.integral_const_mul]
    _ ≤ C * L := mul_le_mul_of_nonneg_left hL hC

end EAS
