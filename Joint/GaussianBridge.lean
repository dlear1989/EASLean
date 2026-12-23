import Gaussian436

open MeasureTheory Set EAS.MixedSobolev EAS.GaussianData
open scoped ENNReal
open EAS.UniformTime

namespace EAS.Mild

variable {d k : ℕ} {σ : ℝ} (hk : ((d+1 : ℕ) : ℝ) < 2 * k)
    (hs : 0 < σ) (hd : σ < (d+1 : ℕ))

include hk hs hd

omit hk hs in
/-- The compression of the arbitrary Gaussian datum, with no normalization of
lambda and no injectivity or ordering condition on the transverse coefficients. -/
theorem gaussian_compression_eq (lam : ℝ) (c : Fin d → ℝ) :
    compressionAt σ EAS.GaussianData.density (EAS.GaussianData.velocity lam c) =
      -lam + EAS.GaussianBlowup.threshold d σ := by
  unfold compressionAt
  change (fderiv ℝ (EAS.GaussianData.velocity lam c) 0
      (EuclideanSpace.single (0 : Fin (d+1)) 1)) 0 +
    EAS.originConvolution (d := d) σ (EAS.GaussianData.density (d := d)) =
      -lam + EAS.GaussianBlowup.threshold d σ
  rw [EAS.GaussianData.longitudinal_derivative,
    EAS.GaussianData.convolution_eq_gamma (by simpa using hd)]
  simp [EAS.GaussianBlowup.threshold]

omit hk hs hd in
/-- The paper's axis-spanning claim, for arbitrary positive transverse coefficients. -/
theorem gaussian_axis_span (lam : ℝ) (c : Fin d → ℝ)
    (hl : 0 < lam) (hc : ∀ j, 0 < c j) :
    Submodule.span ℝ (range (fun j : Fin (d+1) =>
      EAS.GaussianData.velocity lam c (EuclideanSpace.single j 1))) = ⊤ := by
  apply top_le_iff.mp
  intro x _
  have he (j : Fin (d+1)) :
      EuclideanSpace.single j (1 : ℝ) ∈
        Submodule.span ℝ (range (fun i : Fin (d+1) =>
          EAS.GaussianData.velocity lam c (EuclideanSpace.single i 1))) := by
    have hmem0 : EAS.GaussianData.velocity lam c (EuclideanSpace.single j 1) ∈
        Set.range (fun i : Fin (d+1) =>
          EAS.GaussianData.velocity lam c (EuclideanSpace.single i 1)) :=
      ⟨j, rfl⟩
    have hmem := Submodule.subset_span (R := ℝ) hmem0
    have hnon : Real.exp (-1) * EAS.GaussianData.coefficients lam c j ≠ 0 :=
      mul_ne_zero (Real.exp_ne_zero _)
        (EAS.GaussianGeometry.coefficients_ne_zero hl c hc j)
    have h := (Submodule.span ℝ (range (fun i : Fin (d+1) =>
      EAS.GaussianData.velocity lam c (EuclideanSpace.single i 1)))).smul_mem
      (Real.exp (-1) * EAS.GaussianData.coefficients lam c j)⁻¹ hmem
    simpa only [EAS.GaussianGeometry.velocity_axis, smul_smul, inv_mul_cancel₀ hnon,
      one_smul] using h
  have hx : x = ∑ j : Fin (d+1), (x j) • EuclideanSpace.single j (1 : ℝ) := by
    ext i
    simp [Pi.single_apply, mul_ite]
  rw [hx]
  exact Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (he j))

/-- The universal-parameter Gaussian blow-up theorem obtained from the general
StateSpace lemmas, with the exact paper lifespan bound. -/
theorem gaussian_general_breakdown (lam : ℝ) (c : Fin d → ℝ)
    (hc : ∀ j, 0 < c j)
    (hlam : EAS.GaussianBlowup.threshold d σ < lam) :
    ∃ Z : StateSpace (d+1) (k+1),
      InitialFields Z EAS.GaussianData.density (EAS.GaussianData.velocity lam c) ∧
      ∃ L : ℝ, 0 < L ∧ IsLUB (lifetimes σ Z) L ∧ live σ Z = Ico 0 L ∧
        lifeRho σ Z 0 = EAS.GaussianData.density ∧
        lifeVel σ Z 0 = EAS.GaussianData.velocity lam c ∧
        L ≤ 1 / (lam - EAS.GaussianBlowup.threshold d σ) ∧
        (∫⁻ s in Ico (0:ℝ) L,
          eLpNorm (fderiv ℝ (lifeVel σ Z s)) ∞ volume) = ⊤ ∧
        (⨆ s ∈ Ico (0:ℝ) L, eLpNorm (lifeVel σ Z s) ∞ volume) ≤
          eLpNorm (EAS.GaussianData.velocity lam c) ∞ volume := by
  obtain ⟨Z, hZ⟩ := gaussian_state k (EAS.GaussianData.normalization_pos d).le
    (EAS.GaussianData.diagonal (EAS.GaussianData.coefficients lam c))
  have hinit : InitialFields Z EAS.GaussianData.density (EAS.GaussianData.velocity lam c) := hZ
  have hcomp := gaussian_compression_eq hd lam c
  have hn : compressionAt σ EAS.GaussianData.density
      (EAS.GaussianData.velocity lam c) < 0 := by
    rw [hcomp]; linarith
  obtain ⟨L, hLpos, hLub, hlive, hr, hv, hbound, hint, hsup⟩ :=
    pointwise_breakdown hk hs hd hinit
      EAS.GaussianData.density_even
      (EAS.GaussianData.velocity_reflection lam c)
      (EAS.GaussianData.outward_sign lam c (fun j => (hc j).le)) hn
  refine ⟨Z, hinit, L, hLpos, hLub, hlive, hr, hv, ?_, hint, hsup⟩
  rw [hcomp] at hbound
  rwa [show -(-lam + EAS.GaussianBlowup.threshold d σ) =
      lam - EAS.GaussianBlowup.threshold d σ by ring] at hbound

/-- A local solution in the bundle's `InteriorPath` class exists for every
Gaussian StateSpace datum (the remaining uniqueness statement is `InteriorPath.unique`). -/
theorem gaussian_local_solution_exists (lam : ℝ) (c : Fin d → ℝ) :
    ∃ Z : StateSpace (d+1) (k+1),
      InitialFields Z EAS.GaussianData.density (EAS.GaussianData.velocity lam c) ∧
      NonnegativeData Z ∧
      ∃ C : ℝ, 0 < C ∧
        Nonempty (InteriorPath σ Z (1/(2*C*initialSize Z))) := by
  obtain ⟨Z, hZ⟩ := gaussian_state k (EAS.GaussianData.normalization_pos d).le
    (EAS.GaussianData.diagonal (EAS.GaussianData.coefficients lam c))
  have hinit : InitialFields Z EAS.GaussianData.density (EAS.GaussianData.velocity lam c) := hZ
  have hnonneg : NonnegativeData Z := hinit.data
  obtain ⟨C, hC, hloc⟩ :=
    interior_local_to_maximal (n := d+1) (k := k) (σ := σ) hk hs hd
  exact ⟨Z, hinit, hnonneg, C, hC, (hloc Z hnonneg).1⟩

end EAS.Mild
