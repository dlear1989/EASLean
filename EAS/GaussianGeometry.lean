import EAS.GaussianData

namespace EAS.GaussianGeometry

open MeasureTheory Set
open scoped NNReal Topology BigOperators RealInnerProductSpace

open EAS.GaussianData

theorem velocity_axis {d : ℕ} (lam : ℝ) (c : Fin d → ℝ) (j : Fin (d+1)) :
    velocity lam c (EuclideanSpace.single j 1) =
      (Real.exp (-1) * coefficients lam c j) • EuclideanSpace.single j 1 := by
  ext i
  simp only [velocity_apply, base, PiLp.norm_single, norm_one, one_pow]
  by_cases hij : i = j
  · subst i
    simp
  · simp [Pi.single_apply, hij]

theorem coefficients_ne_zero {d : ℕ} {lam : ℝ} (hlam : 0 < lam) (c : Fin d → ℝ)
    (hc : ∀ j, 0 < c j) (j : Fin (d+1)) : coefficients lam c j ≠ 0 := by
  refine Fin.cases ?_ (fun k => ?_) j
  · exact neg_ne_zero.mpr hlam.ne'
  · exact (hc k).ne'

/-- The example is genuinely multidimensional: the range of its velocity
spans the entire space, with every coordinate component nontrivial. -/
theorem span_range_velocity {d : ℕ} {lam : ℝ} (hlam : 0 < lam) (c : Fin d → ℝ) (hc : ∀ j, 0 < c j) :
    Submodule.span ℝ (range (velocity lam c)) = ⊤ := by
  apply top_le_iff.mp
  intro x _
  have he (j : Fin (d+1)) : EuclideanSpace.single j (1 : ℝ) ∈ Submodule.span ℝ (range (velocity lam c)) := by
    have hmem := Submodule.subset_span (R := ℝ) (mem_range_self (EuclideanSpace.single j (1 : ℝ)) :
      velocity lam c (EuclideanSpace.single j 1) ∈ range (velocity lam c))
    have hnon : Real.exp (-1) * coefficients lam c j ≠ 0 :=
      mul_ne_zero (Real.exp_ne_zero _) (coefficients_ne_zero hlam c hc j)
    have h := (Submodule.span ℝ (range (velocity lam c))).smul_mem (Real.exp (-1) * coefficients lam c j)⁻¹ hmem
    simpa only [velocity_axis, smul_smul, inv_mul_cancel₀ hnon, one_smul] using h
  have hx : x = ∑ j : Fin (d+1), (x j) • EuclideanSpace.single j (1 : ℝ) := by
    ext i
    simp [Pi.single_apply, mul_ite]
  rw [hx]
  exact Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (he j))

/-- A quarter turn in the j,k coordinate plane, fixing its orthogonal
complement. The coefficient asymmetry will break covariance under it. -/
noncomputable def quarterTurn {d : ℕ} (j k : Fin (d+1)) : OriginSpace d →L[ℝ] OriginSpace d :=
  ContinuousLinearMap.id ℝ _ - (EuclideanSpace.proj j).smulRight (EuclideanSpace.single j 1) -
    (EuclideanSpace.proj k).smulRight (EuclideanSpace.single k 1) -
    (EuclideanSpace.proj k).smulRight (EuclideanSpace.single j 1) +
    (EuclideanSpace.proj j).smulRight (EuclideanSpace.single k 1)

theorem quarterTurn_apply {d : ℕ} (j k : Fin (d+1)) (hjk : j ≠ k) (x : OriginSpace d) (i : Fin (d+1)) :
    quarterTurn j k x i = if i = j then -x k else if i = k then x j else x i := by
  by_cases hij : i = j
  · subst i
    simp [quarterTurn, hjk, Ne.symm hjk]
  · by_cases hik : i = k
    · subst i
      simp [quarterTurn, hij, hjk, Ne.symm hjk]
    · simp [quarterTurn, hij, hik]

theorem quarterTurn_norm {d : ℕ} (j k : Fin (d+1)) (hjk : j ≠ k) (x : OriginSpace d) :
    ‖quarterTurn j k x‖ = ‖x‖ := by
  have he (i : Fin (d+1)) : (quarterTurn j k x i)^2 = (x (Equiv.swap j k i))^2 := by
    rw [quarterTurn_apply j k hjk]
    by_cases hij : i = j
    · subst i
      simp
    · by_cases hik : i = k
      · subst i
        simp [hij]
      · simp [hij, hik, Equiv.swap_apply_of_ne_of_ne hij hik]
  have hn : ‖quarterTurn j k x‖^2 = ‖x‖^2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    simp_rw [he]
    exact (Equiv.swap j k).sum_comp Finset.univ (fun i => (x i)^2) (by intro i hi; exact Finset.mem_univ i)
  nlinarith [norm_nonneg (quarterTurn j k x), norm_nonneg x]

theorem quarterTurn_isometry {d : ℕ} (j k : Fin (d+1)) (hjk : j ≠ k) : Isometry (quarterTurn j k) := by
  apply Isometry.of_dist_eq
  intro x y
  rw [dist_eq_norm, dist_eq_norm, ← map_sub, quarterTurn_norm j k hjk]

/-- Unequal coefficients destroy rotational covariance in that plane. -/
theorem not_covariant {d : ℕ} (lam : ℝ) (c : Fin d → ℝ)
    (j k : Fin (d+1)) (hjk : j ≠ k) (hc : coefficients lam c j ≠ coefficients lam c k) :
    velocity lam c (quarterTurn j k (EuclideanSpace.single j 1)) ≠
      quarterTurn j k (velocity lam c (EuclideanSpace.single j 1)) := by
  have he : quarterTurn j k (EuclideanSpace.single j 1) = EuclideanSpace.single k 1 := by
    ext i
    rw [quarterTurn_apply j k hjk]
    by_cases hij : i = j
    · subst i; simp [hjk, Ne.symm hjk]
    · by_cases hik : i = k
      · subst i; simp [hij]
      · simp [hij, hik]
  intro h
  rw [he, velocity_axis, velocity_axis, map_smul, he] at h
  have hh := congrArg (fun x : OriginSpace d => x k) h
  simp at hh
  exact hc hh.symm

end EAS.GaussianGeometry

#print axioms EAS.GaussianGeometry.span_range_velocity
#print axioms EAS.GaussianGeometry.quarterTurn_isometry
#print axioms EAS.GaussianGeometry.not_covariant
