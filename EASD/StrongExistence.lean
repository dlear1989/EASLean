import EASD.StrongClassical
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

attribute [local instance] stateNormed
local instance (n k : ℕ) (T : ℝ) : NormedSpace ℝ (Path (StateSpace n k) T) :=
  @pathNormed (StateSpace n k) _ (stateNormed n k) T
variable {T ε : ℝ} (hT : 0 ≤ T) [NeZero n] (hk : (n : ℝ) < 2 * k)
variable {σ δ : ℝ} (hs : 0 < σ) (hd : σ < n) (hε : 0 < ε)
    (μ : Mollifier n) (hδ : 0 < δ)
    {u : Path (StateSpace n (k+1)) T} {v : Path (StateSpace n (k+1)) T}


theorem uniform_timed_family :
    ∃ C : ℝ, 0 < C ∧ ∀ Z : StateSpace n (k+1), NonnegativeData Z →
      ∃ b : TimedFamily hk hs hd μ Z, b.T = 1/(2*C*initialSize Z) := by
  obtain ⟨C,hC,h⟩ := viscous_lifted_time hk hs hd
  refine ⟨C,hC,fun Z hp => ?_⟩
  have ha := lt_of_lt_of_le zero_lt_one (initial_one Z)
  let τ := 1/(2*C*initialSize Z)
  have ht : 0 < τ := by unfold τ; positivity
  let e := fun j : ℕ => 1 / ((j : ℝ) + 1)
  have he (j : ℕ) : 0 < e j := by unfold e; positivity
  have hj (j : ℕ) : ∃ U : Path (StateSpace n (k+1)) τ,
      Viscous hk hs hd (he j) ht.le (mollifyState μ (he j) Z) U ∧
        ∀ s, initialSize (U s) ≤ 2*initialSize Z :=
    (h _ ha (he j) _ (initial_mollify_le μ (he j) Z)
      (mollified_classical_lift hk hs hd (he j) μ (he j) Z hp)).choose_spec.exists
  choose U hU hsize using hj
  have hb (j) : ‖U j‖ ≤ (1+n:ℝ)*(2*initialSize Z) := by
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro s
    exact (state_le_exact (U j s)).trans (mul_le_mul_of_nonneg_left (hsize j s) (by positivity))
  obtain ⟨D,hD,hh⟩ := uniform_time_bounds hk hs hd μ ((1+n:ℝ)*(2*initialSize Z)) (by positivity)
  have hsml (j) : e j ≤ 1 := div_le_self zero_le_one (by simp)
  exact ⟨⟨τ,ht,e,tendsto_one_div_add_atTop_nhds_zero_nat,he,hsml,U,hU,hsize,hb,D,hD,
    fun j => hh ht.le (he j) (he j) Z (hU j) (hb j) (hsml j)⟩,rfl⟩

include hk hs hd in
theorem local_classical_existence :
    ∃ C : ℝ, 0 < C ∧ ∀ Z : StateSpace n (k+1), NonnegativeData Z →
      Nonempty (ClassicalEuler σ Z (1/(2*C*initialSize Z))) := by
  obtain ⟨C,hC,h⟩ := uniform_timed_family hk hs hd (standardMollifier n)
  refine ⟨C,hC,fun Z hp => ?_⟩
  let b := Classical.choose (h Z hp)
  have he : b.T = 1/(2*C*initialSize Z) := Classical.choose_spec (h Z hp)
  let p := Classical.choice b.extract
  let w := Classical.choice (p.bounded hp)
  rw [← he]
  exact w.classical hp

include hk hs hd in
theorem local_classical_uniform (A : ℝ) (hA : 0 < A) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ Z : StateSpace n (k+1), NonnegativeData Z → initialSize Z ≤ A →
      ∃ T : ℝ, τ ≤ T ∧ Nonempty (ClassicalEuler σ Z T) := by
  obtain ⟨C,hC,h⟩ := local_classical_existence hk hs hd
  refine ⟨1/(2*C*A),by positivity,fun Z hp hz => ⟨_,?_,h Z hp⟩⟩
  have hh := lt_of_lt_of_le zero_lt_one (initial_one Z)
  gcongr

end
end EAS.Mild
#print axioms EAS.Mild.uniform_timed_family
#print axioms EAS.Mild.local_classical_existence
#print axioms EAS.Mild.local_classical_uniform

