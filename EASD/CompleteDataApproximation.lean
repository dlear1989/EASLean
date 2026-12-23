import EASD.HomogeneousUniformBridge

open MeasureTheory SobolevSpace.Approximation Filter Set
open scoped ENNReal Topology

namespace EAS.MixedSobolev
noncomputable section

/-- Convergence in L∞ ∩ dotHk now follows from the actual weak derivatives:
uniform continuity is a conclusion of the homogeneous embedding. -/
theorem mollifyVelocity_tendsto_of_order {n k : ℕ} [NeZero n]
    (hk : (n : ℝ) < 2 * k) (μ : Mollifier n) (U : VelocitySpace n k (Point n))
    (ε : ℕ → ℝ) (hε : ∀ i, 0 < ε i) (hε0 : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun i => mollifyVelocity μ (hε i) U) atTop (𝓝 U) := by
  obtain ⟨u, hu, hae⟩ := EAS.HomogeneousEmbedding.velocity_uniform_representative hk U
  exact mollifyVelocity_tendsto μ U u hae hu ε hε hε0

/-- Strong convergence of the homogeneous velocity along all positive scales,
without an extra representative hypothesis. -/
theorem mollifyVelocityReal_tendsto_of_order {n k : ℕ} [NeZero n]
    (hk : (n : ℝ) < 2 * k) (μ : Mollifier n) (U : VelocitySpace n k (Point n)) :
    Tendsto (fun ε => mollifyVelocityReal μ ε U) (nhdsWithin 0 (Ioi 0)) (𝓝 U) := by
  obtain ⟨u, hu, hae⟩ := EAS.HomogeneousEmbedding.velocity_uniform_representative hk U
  exact mollifyVelocityReal_tendsto μ U u hae hu

/-- The article's full initial-data approximation, with one common mollifier for
H^m ∩ W^{1,1} density and L∞ ∩ dotH^{m+1} velocity. No L² norm of u and no
independent uniform-continuity hypothesis are introduced. -/
theorem mollifyStateReal_tendsto_of_order {n m : ℕ} [NeZero n]
    (hm : (n : ℝ) < 2 * (m + 1)) (μ : Mollifier n) (U : StateSpace n m) :
    Tendsto (fun ε => mollifyStateReal μ ε U) (nhdsWithin 0 (Ioi 0)) (𝓝 U) := by
  obtain ⟨u, hu, hae⟩ := EAS.HomogeneousEmbedding.velocity_uniform_representative
    (n := n) (k := m + 1)
      (by simpa only [Nat.cast_add, Nat.cast_one] using hm) U.2
  exact mollifyStateReal_tendsto μ U u hae hu

/-- In particular, the regularity assumed by the manuscript implies full strong
approximation in its spatial Banach space. -/
theorem article_data_approximation {n m : ℕ} [NeZero n]
    (hm : (n : ℝ) / 2 + 1 < m) (μ : Mollifier n) (U : StateSpace n m) :
    Tendsto (fun ε => mollifyStateReal μ ε U) (nhdsWithin 0 (Ioi 0)) (𝓝 U) := by
  apply mollifyStateReal_tendsto_of_order _ μ U
  linarith

end
end EAS.MixedSobolev

#print axioms EAS.MixedSobolev.mollifyVelocity_tendsto_of_order
#print axioms EAS.MixedSobolev.mollifyVelocityReal_tendsto_of_order
#print axioms EAS.MixedSobolev.mollifyStateReal_tendsto_of_order
#print axioms EAS.MixedSobolev.article_data_approximation
