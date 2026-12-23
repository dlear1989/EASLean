import EASD.LifeCommCap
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

variable {Z : StateSpace n (k+1)} {hk : (n : ℝ) < 2 * k} {hs : 0 < σ} {hd : σ < n}
  {μ : Mollifier n} (b : TimedFamily hk hs hd μ Z)

variable {b : TimedFamily hk hs hd μ Z} (p : LocalExtraction b)

variable {p : LocalExtraction b} (w : BoundedLimit p)
open scoped NNReal


open scoped InnerProductSpace
local instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩

omit [NeZero n] in
theorem row_algebra {A B C D X Y F Q : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hc : 0 ≤ C) (hd : 0 ≤ D) (hx : 0 ≤ X) (hf : 0 ≤ F)
    (hf' : F ≤ A*X) (hq : Q ≤ B*X) (hy : Y ≤ C*F) {L : ℝ} (hl : L ≤ D) :
    2*((Y+Q)*F + 1/2*L*F^2) ≤ 2*((C*A+B)*A+1/2*D*A^2)*X^2 := by
  have he : Y+Q ≤ C*(A*X)+B*X :=
    add_le_add (hy.trans (mul_le_mul_of_nonneg_left hf' hc)) hq
  have h1 := mul_le_mul he hf' hf (by positivity)
  have h2 := mul_le_mul (mul_le_mul_of_nonneg_left hl (by norm_num : (0:ℝ) ≤ 1/2))
    (pow_le_pow_left₀ hf hf' 2) (sq_nonneg _) (by positivity)
  exact (mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by norm_num : (0:ℝ) ≤ 2)).trans
    (le_of_eq (by ring))

def rowFactor (μ : Mollifier n) (L A B : ℝ) :=
  2*((commFactor μ L*A+B)*A+1/2*L*A^2)

theorem BoundedLimit.row_local {f q : ℝ → Row2 n} {M G L A B : ℝ} {X : ℝ → ℝ}
    (hf : ∀ s, ‖f s‖ ≤ M) (hq : ∀ s, ‖q s‖ ≤ G)
    (hw : Continuous fun s => toWeakSpace ℝ _ (f s))
    (hc : ∀ φ, Continuous (w.rowRhs f q φ))
    (hder : ∀ φ, ∀ s ∈ Ioo (0:ℝ) b.T,
      HasDerivAt (fun r => rowTest φ (f r)) (w.rowRhs f q φ s) s)
    (hx : Continuous X) (ht : t ∈ Icc (0:ℝ) b.T)
    (hL : 0 ≤ L) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hsize : ∀ s ∈ Ioo (0:ℝ) t, coefficientSize hk (w.state s) ≤ L)
    (hrow : ∀ s ∈ Ioo (0:ℝ) t, 0 ≤ X s ∧ ‖f s‖ ≤ A*X s ∧ ‖q s‖ ≤ B*X s) :
    ‖f t‖^2 ≤ ‖f 0‖^2 + rowFactor μ L A B * accum (fun s => X s ^ 2) t := by
  let g := fun s => rowFactor μ L A B * X s ^ 2
  have hg : Continuous g := continuous_const.mul (hx.pow 2)
  have he : accum g t = rowFactor μ L A B * accum (fun s => X s ^ 2) t := by
    unfold accum g
    rw [intervalIntegral.integral_const_mul]
  rw [← he]
  apply w.row_growth hf hq hw hc hder hg ht
  intro s j ε hε
  obtain ⟨h1,h2,h3⟩ := hrow s j
  exact row_algebra ha hb (commFactor_pos hL) hL h1 (norm_nonneg _) h2 h3
    (w.comm_local s (hsize s j) hε f) (w.diag_cap s (hsize s j))

end
end EAS.Mild
#print axioms EAS.Mild.row_algebra
#print axioms EAS.Mild.BoundedLimit.row_local

