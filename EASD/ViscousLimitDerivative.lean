import EASD.ViscousLocalExtraction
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

def columnsD (g : Fin n → ℝ) : Pt n →L[ℝ] ℝ :=
  ∑ i, (EuclideanSpace.proj i : Pt n →L[ℝ] ℝ).smulRight (g i)

omit [NeZero n] in
theorem columnsD_single (g : Fin n → ℝ) (i : Fin n) :
    columnsD g (EuclideanSpace.single i 1) = g i := by
  simp [columnsD,PiLp.single_apply]

theorem uniform_columnsD {X : Type*} {K : Set X} (F : ℕ → X → Pt n →L[ℝ] ℝ)
    (g : Fin n → X → ℝ) (h : ∀ i, TendstoUniformlyOn
      (fun j x => F j x (EuclideanSpace.single i 1)) (g i) atTop K) :
    TendstoUniformlyOn F (fun x => columnsD (fun i => g i x)) atTop K := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro e he
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hh := eventually_all.mpr fun i => Metric.tendstoUniformlyOn_iff.mp (h i)
    (e/n) (by positivity)
  filter_upwards [hh] with j hj x hx
  rw [dist_eq_norm]
  apply (norm_columns_aux _).trans_lt
  calc
    _ < ∑ _i : Fin n, e/n := by
      apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
      intro i _
      rw [sub_apply,columnsD_single,← dist_eq_norm]
      exact hj i x hx
    _ = e := by simp [mul_div_cancel₀ _ hn.ne']

theorem limit_partial (f : ℕ → Pt n → ℝ) (g : Pt n → ℝ) (d : Fin n → Pt n → ℝ)
    (hf : ∀ j, Differentiable ℝ (f j))
    (hg : ∀ x, Tendsto (fun j => f j x) atTop (𝓝 (g x)))
    (hd : ∀ i K, IsCompact K → TendstoUniformlyOn (fun j => PDE.partialDeriv i (f j))
      (d i) atTop K) (x : Pt n) :
    HasFDerivAt g (columnsD (fun i => d i x)) x := by
  have hh := uniform_columnsD (fun j => fderiv ℝ (f j)) d
    (fun i => hd i _ (isCompact_closedBall x 1))
  exact hasFDerivAt_of_tendstoUniformlyOn Metric.isOpen_ball (hh.mono Metric.ball_subset_closedBall)
    (fun j y _ => (hf j y).hasFDerivAt) (fun y _ => hg y) (Metric.mem_ball_self zero_lt_one)

end
end EAS.Mild
#print axioms EAS.Mild.columnsD_single
#print axioms EAS.Mild.uniform_columnsD
#print axioms EAS.Mild.limit_partial

