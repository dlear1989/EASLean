import EASD.FarProduct
open MeasureTheory Metric Set SobolevSpace.Approximation PDE
open scoped Topology
namespace EAS.HomogeneousInterpolation
noncomputable section
variable {n : ℕ} {σ : ℝ}
open EAS.MixedSobolev
open scoped ENNReal
open SobolevSpace SobolevSpace.GraphSpace
open scoped Sobolev
variable {k : ℕ}
variable [NeZero n] (hk0 : 0 < k) (hk : (n : ℝ) < 2 * k)

def farVector (σ : ℝ) (ρ : Point n → ℝ) (u : Point n → Point n) (x : Point n) :=
  ∫ y, kernelForce (smoothFar σ) ρ u x y

omit [NeZero n] in
theorem farVector_component (hs : 0 < σ) {ρ : Point n → ℝ} {u : Point n → Point n}
    (hi : Integrable ρ) (hc : Continuous u) {V : ℝ} (hb : ∀ x, ‖u x‖ ≤ V)
    (x : Point n) (j : Fin n) :
    farVector σ ρ u x j =
      farScalarConv σ (fun y => ρ y * u y j) x - u x j * farScalarConv σ ρ x := by
  let L : Point n →L[ℝ] ℝ := EuclideanSpace.proj j
  obtain ⟨_,hg,he⟩ := far_convolution_identity hs.le hi hc hb x
  change L (∫ y, kernelForce (smoothFar σ) ρ u x y) = _
  rw [he,map_sub,map_smul,← L.integral_comp_comm hg]
  simp only [map_smul,smul_eq_mul]
  change farScalarConv σ (fun y => ρ y * u y j) x - farScalarConv σ ρ x * u x j = _
  rw [mul_comm (farScalarConv σ ρ x)]

omit [NeZero n] in
theorem assembleAxes_ae (S : Fin n → VelocitySpace n k ℝ) (g : Point n → Point n)
    (he : ∀ j, ((S j).val.1 : Point n → ℝ) =ᵐ[volume] fun x => g x j) :
    ((assembleAxes S).val.1 : Point n → Point n) =ᵐ[volume] g := by
  let L : VelocitySpace n k (Point n) →L[ℝ] Lp (Point n) ∞ (volume : Measure (Point n)) :=
    (ContinuousLinearMap.fst ℝ _ _).comp (graph n k (Point n)).subtypeL
  change (L (assembleAxes S) : Point n → Point n) =ᵐ[volume] g
  rw [assembleAxes,map_sum]
  have ha : ∀ᵐ x ∂volume, ∀ j : Fin n,
      L (mapHomogeneous (injectAxis j) (S j)) x = injectAxis j (g x j) := by
    apply ae_all_iff.mpr
    intro j
    filter_upwards [(injectAxis j).coeFn_compLp (S j).val.1,he j] with x hx hy
    exact hx.trans (congrArg (injectAxis j) hy)
  filter_upwards [Lp.coeFn_finsetSum Finset.univ
    (fun j => L (mapHomogeneous (injectAxis j) (S j))),ha] with x hx h1
  rw [hx, Finset.sum_apply]
  simp_rw [h1]
  ext i
  simp [injectAxis, Pi.single_apply]

omit [NeZero n] in
theorem graph_projection_le (U : VelocitySpace n k (Point n)) (j : Fin n) :
    ‖mapHomogeneous (EuclideanSpace.proj j) U‖ ≤ ‖U‖ := by
  apply max_le
  · exact (mapHomogeneous_base_norm _ U).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (euclidean_projection_norm_le_one j)).trans
        (graph_base_le U))
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg U)).mpr
  intro a
  exact (mapHomogeneous_top_norm _ U a).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (euclidean_projection_norm_le_one j)).trans
      (graph_word_le U a))

end
end EAS.HomogeneousInterpolation
#print axioms EAS.HomogeneousInterpolation.farVector_component
#print axioms EAS.HomogeneousInterpolation.assembleAxes_ae
#print axioms EAS.HomogeneousInterpolation.graph_projection_le
