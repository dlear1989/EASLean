import EAS.AlignmentIntegrability

namespace EAS.SingularKernelDerivative

open scoped RealInnerProductSpace

/-- Chain rule for a negative power of the norm away from zero. -/
theorem kernel_along_curve {d : ℕ} {σ t : ℝ}
    {f : ℝ → OriginSpace d} {f' : OriginSpace d}
    (hf : HasDerivAt f f' t) (hne : f t ≠ 0) :
    HasDerivAt (fun s => ‖f s‖ ^ (-σ))
      (-σ * ⟪f t, f'⟫ / (‖f t‖ ^ (σ + 2))) t := by
  have hn : ‖f t‖ ≠ 0 := norm_ne_zero_iff.mpr hne
  have h := hf.norm_sq.rpow_const (p := -σ / 2) (Or.inl (pow_ne_zero 2 hn))
  have heq : (fun s => (‖f s‖ ^ 2) ^ (-σ / 2)) = (fun s => ‖f s‖ ^ (-σ)) := by
    funext s
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg (f s))]
    congr 1
    ring
  rw [heq] at h
  have hp : (‖f t‖ ^ 2) ^ (-σ / 2 - 1) = ‖f t‖ ^ (-(σ + 2)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg (f t))]
    congr 1
    ring
  convert h using 1
  rw [hp, Real.rpow_neg (norm_nonneg (f t)), div_eq_mul_inv]
  ring

/-- The directional kernel derivative in the ith coordinate direction. -/
theorem kernel_coordinate {d : ℕ} (i : Fin (d + 1)) (σ : ℝ)
    (x y : OriginSpace d) (hne : x ≠ y) :
    HasDerivAt (fun s : ℝ =>
      ‖x + s • EuclideanSpace.single i (1 : ℝ) - y‖ ^ (-σ))
      (-σ * (x i - y i) / (‖x - y‖ ^ (σ + 2))) 0 := by
  have hf : HasDerivAt (fun s : ℝ => x + s • EuclideanSpace.single i (1 : ℝ) - y)
      (EuclideanSpace.single i 1) 0 := by
    simpa using ((hasDerivAt_const (0 : ℝ) x).add
      ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ)))).sub_const y
  have hz : x + (0 : ℝ) • EuclideanSpace.single i 1 - y ≠ 0 := by
    simpa using sub_ne_zero.mpr hne
  have h := kernel_along_curve (σ := σ) hf hz
  simpa only [zero_smul, add_zero, EuclideanSpace.inner_single_right,
    RCLike.conj_to_real, one_mul, PiLp.sub_apply] using h

/-- Pointwise derivative of the integrand, before justifying interchange
with the spatial integral. The velocity increment remains inside. -/
theorem alignment_integrand_coordinate {d : ℕ}
    (i : Fin (d + 1)) (σ : ℝ) (ρ v : OriginSpace d → ℝ)
    (x y : OriginSpace d) (dv : ℝ) (hne : x ≠ y)
    (hv : HasDerivAt (fun s : ℝ => v (x + s • EuclideanSpace.single i 1)) dv 0) :
    HasDerivAt (fun s : ℝ =>
      ‖x + s • EuclideanSpace.single i 1 - y‖ ^ (-σ) *
        (v y - v (x + s • EuclideanSpace.single i 1)) * ρ y)
      (-σ * EAS.AlignmentIntegrability.gradientTerm i σ ρ v x y -
        dv * (‖x - y‖ ^ (-σ) * ρ y)) 0 := by
  have h := ((kernel_coordinate i σ x y hne).mul
    ((hasDerivAt_const (0 : ℝ) (v y)).sub hv)).mul_const (ρ y)
  simp only [Pi.sub_apply, Pi.mul_apply, zero_smul, add_zero, zero_sub] at h
  convert h using 1
  dsimp only [EAS.AlignmentIntegrability.gradientTerm]
  ring

end EAS.SingularKernelDerivative

#print axioms EAS.SingularKernelDerivative.kernel_along_curve
#print axioms EAS.SingularKernelDerivative.kernel_coordinate
#print axioms EAS.SingularKernelDerivative.alignment_integrand_coordinate
