import EAS.HalfSpaceOutwardSign

namespace EAS.HalfSpaceKernelSource

open Set MeasureTheory
open scoped BoundedContinuousFunction

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

abbrev Positive (j : Fin n) := {x : E // 0 < x j}

/-- Lebesgue measure on the open coordinate half-space, expressed on its subtype. -/
noncomputable def halfSpaceVolume (j : Fin n) : Measure (Positive j) :=
  volume.comap (fun x : Positive j => x.val)

instance halfSpaceVolume_nullSingleton (j : Fin n) :
    NullSingletonClass (halfSpaceVolume j) := by
  have : Nonempty (Fin n) := ⟨j⟩
  have hset : MeasurableSet {x : E | 0 < x j} :=
    (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) j).continuous).measurableSet
  constructor
  intro x
  change (volume.comap (fun y : Positive j => y.val)) {x} = 0
  calc
    _ = volume ((fun y : Positive j => y.val) '' ({x} : Set (Positive j))) :=
      (MeasurableEmbedding.subtype_coe hset).comap_apply volume {x}
    _ = 0 := by simp

/-- Source weight in the reflected equation, including the density. -/
noncomputable def sourceWeight (j : Fin n) (σ : ℝ) (ρ : E → ℝ)
    (x y : Positive j) : ℝ :=
  (dist x.val y.val ^ (-σ) - dist x.val (EAS.reflectCoord j y.val) ^ (-σ)) * ρ y.val

/-- The sum of the two reflected kernels gives the damping coefficient. -/
noncomputable def dampingWeight (j : Fin n) (σ : ℝ) (ρ : E → ℝ)
    (x y : Positive j) : ℝ :=
  (dist x.val y.val ^ (-σ) + dist x.val (EAS.reflectCoord j y.val) ^ (-σ)) * ρ y.val

/-- The diagonal is negligible. This matters because the real-valued kernel
uses Lean's totalized power at distance zero. -/
theorem weight_bounds_ae
    (j : Fin n) {σ : ℝ} (hσ : 0 ≤ σ) (ρ : E → ℝ)
    {μ : Measure (Positive j)} [NullSingletonClass μ] (x : Positive j)
    (hρ : ∀ᵐ y ∂μ, 0 ≤ ρ y.val) :
    ∀ᵐ y ∂μ, 0 ≤ sourceWeight j σ ρ x y ∧
      sourceWeight j σ ρ x y ≤ dampingWeight j σ ρ x y := by
  filter_upwards [hρ, μ.ae_ne x] with y hy hne
  have hxy : x.val ≠ y.val := by
    intro h
    exact hne (Subtype.ext h.symm)
  exact EAS.reflected_weight_bounds j hσ x.property.le y.property.le hxy hy

/-- Integrability and the coefficient bound follow from the integrable
sum kernel. A separate source-positivity or source-integrability hypothesis
is not needed. This applies in particular to `halfSpaceVolume j`. -/
theorem source_integrable_and_bounds
    (j : Fin n) {σ : ℝ} (hσ : 0 ≤ σ) (ρ : E → ℝ)
    {μ : Measure (Positive j)} [NullSingletonClass μ] (x : Positive j)
    (hρm : AEStronglyMeasurable (fun y : Positive j => ρ y.val) μ)
    (hρ : ∀ᵐ y ∂μ, 0 ≤ ρ y.val)
    (hD : Integrable (dampingWeight j σ ρ x) μ) :
    Integrable (sourceWeight j σ ρ x) μ ∧
      0 ≤ (∫ y, sourceWeight j σ ρ x y ∂μ) ∧
      (∫ y, sourceWeight j σ ρ x y ∂μ) ≤ ∫ y, dampingWeight j σ ρ x y ∂μ := by
  have hw := weight_bounds_ae j hσ ρ x hρ
  have hR : Measurable (fun y : Positive j => EAS.reflectCoord j y.val) :=
    ((EAS.reflectCoord_isometry j).continuous.comp continuous_subtype_val).measurable
  have hk : Measurable (fun y : Positive j =>
      dist x.val y.val ^ (-σ) - dist x.val (EAS.reflectCoord j y.val) ^ (-σ)) := by
    fun_prop
  have hm : AEStronglyMeasurable (sourceWeight j σ ρ x) μ :=
    hk.aestronglyMeasurable.mul hρm
  have hi : Integrable (sourceWeight j σ ρ x) μ := by
    apply hD.mono' hm
    filter_upwards [hw] with y hy
    rw [Real.norm_eq_abs, abs_of_nonneg hy.1]
    exact hy.2
  exact ⟨hi, integral_nonneg_of_ae (hw.mono (fun _ h => h.1)),
    integral_mono_ae hi hD (hw.mono (fun _ h => h.2))⟩

/-- Specialize sign propagation to the actual reflected singular kernels.
The PDE still supplies the reflected equation, flow, and finite uniform
convolution bound. Geometry and nonnegative density discharge all source
sign, source-mass comparison, and source-integrability assumptions. -/
theorem outward_sign_of_kernel_equation
    (j : Fin n) {σ T C : ℝ} (hσ : 0 ≤ σ) (hC : 0 ≤ C)
    (u : ℝ → E →ᵇ ℝ) (ρ : ℝ → E → ℝ)
    (X : ℝ → Positive j → Positive j) (dz b : Positive j → ℝ → ℝ)
    {μ : Measure (Positive j)} [NullSingletonClass μ]
    (hu : ContinuousOn u (Icc 0 T))
    (hodd : ∀ t ∈ Icc 0 T, ∀ x, u t (EAS.reflectCoord j x) = -u t x)
    (hinit : ∀ x, 0 ≤ x j * u 0 x)
    (honto : ∀ t ∈ Icc 0 T, Function.Surjective (X t))
    (hz : ∀ a, ContinuousOn (fun s => u s (X s a).val) (Icc 0 T))
    (hbc : ∀ a, ContinuousOn (b a) (Icc 0 T))
    (hd : ∀ a s, s ∈ Ioo 0 T →
      HasDerivAt (fun r => u r (X r a).val) (dz a s) s)
    (hρm : ∀ s ∈ Icc 0 T,
      AEStronglyMeasurable (fun y : Positive j => ρ s y.val) μ)
    (hρ : ∀ s ∈ Icc 0 T, ∀ᵐ y ∂μ, 0 ≤ ρ s y.val)
    (hD : ∀ a s, s ∈ Icc 0 T → Integrable (dampingWeight j σ (ρ s) (X s a)) μ)
    (hb : ∀ a s, s ∈ Icc 0 T →
      b a s = ∫ y, dampingWeight j σ (ρ s) (X s a) y ∂μ)
    (hCbound : ∀ a s, s ∈ Ioo 0 T → b a s ≤ C)
    (heq : ∀ a s, s ∈ Ioo 0 T →
      dz a s + b a s * u s (X s a).val =
        ∫ y, sourceWeight j σ (ρ s) (X s a) y * u s y.val ∂μ) :
    ∀ t ∈ Icc 0 T, ∀ x, 0 ≤ x j * u t x := by
  have hcoeff (a : Positive j) (s : ℝ) (hs : s ∈ Icc 0 T) :=
    source_integrable_and_bounds j hσ (ρ s) (X s a) (hρm s hs) (hρ s hs) (hD a s hs)
  apply EAS.HalfSpaceOutwardSign.outward_sign_of_reflected_equation
    j u X dz b (fun a s => sourceWeight j σ (ρ s) (X s a))
    hC hu hodd hinit honto hz hbc
  · intro a s hs
    rw [hb a s hs]
    exact (hcoeff a s hs).2.1.trans (hcoeff a s hs).2.2
  · exact hd
  · intro a s hs
    exact (hcoeff a s ⟨hs.1.le, hs.2.le⟩).1
  · intro a s hs
    apply (hcoeff a s ⟨hs.1.le, hs.2.le⟩).1.mul_bdd
    · exact ((u s).continuous.comp continuous_subtype_val).aestronglyMeasurable
    · exact Filter.Eventually.of_forall (fun y => (u s).norm_coe_le_norm y.val)
  · intro a s hs
    exact (weight_bounds_ae j hσ (ρ s) (X s a) (hρ s ⟨hs.1.le, hs.2.le⟩)).mono
      (fun _ h => h.1)
  · intro a s hs
    exact (hcoeff a s ⟨hs.1.le, hs.2.le⟩).2.2.trans
      ((hb a s ⟨hs.1.le, hs.2.le⟩).symm.trans_le (hCbound a s hs))
  · exact heq

end EAS.HalfSpaceKernelSource

#print axioms EAS.HalfSpaceKernelSource.weight_bounds_ae
#print axioms EAS.HalfSpaceKernelSource.source_integrable_and_bounds
#print axioms EAS.HalfSpaceKernelSource.outward_sign_of_kernel_equation

#print axioms EAS.HalfSpaceKernelSource.halfSpaceVolume_nullSingleton
