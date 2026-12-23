import EASD.LifeRealize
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

theorem BoundedLimit.smooth_growth {f d : ℝ → Row2 n} {R : ℝ} {g : ℝ → ℝ}
    (he : 0 < ε) (hw : Continuous fun t => toWeakSpace ℝ _ (f t))
    (hb : ∀ t, ‖d t‖ ≤ R)
    (hc : ∀ φ, Continuous fun t => rowTest φ (d t))
    (hder : ∀ φ, ∀ t ∈ Ioo (0:ℝ) b.T,
      HasDerivAt (fun s => rowTest φ (smoothRow μ he f s)) (rowTest φ (d t)) t)
    (hg : Continuous g) (ht : t ∈ Icc (0:ℝ) b.T)
    (hr : ∀ s ∈ Ioo (0:ℝ) t,
      2 * (‖d s - w.smoothDrift he f s‖ * ‖f s‖ +
        1/2 * diagSum (w.field s) * ‖f s‖^2) ≤ g s) :
    ‖smoothRow μ he f t‖^2 ≤ ‖smoothRow μ he f 0‖^2 + accum g t := by
  have hu := weak_by_tests rowTest rowTest_inj d hb hc
  have hv : Continuous fun t => toWeakSpace ℝ _ (smoothRow μ he f t) :=
    (WeakSpace.map (mollifierRowCLM μ he)).continuous.comp hw
  have hp (s) (j : s ∈ Icc (0:ℝ) b.T) :=
    primitive_by_tests rowTest rowTest_inj hv hu hb hder j
  have hj : Icc (0:ℝ) t ⊆ Icc (0:ℝ) b.T := Icc_subset_Icc_right ht.2
  refine compare_accum (T:=t) (d:=fun s => 2 * ⟪d s,smoothRow μ he f s⟫_ℝ)
    (((primitive_cont hu hb hp).norm.pow 2).mono hj) hg
    (fun s j => primitive_energy_deriv hu hb hp ⟨j.1,j.2.trans_le ht.2⟩) ?_
    (right_mem_Icc.mpr ht.1)
  intro s j
  have hbase : (mollifierH1CLM μ he (f s)).val (baseIndex n 1) = smoothRow μ he f s :=
    mollifierH1CLM_base μ he (f s)
  apply (le_abs_self _).trans
  apply le_trans _ (hr s j)
  rw [← hbase]
  apply abs_row_energy _ _ _ le_rfl _ le_rfl
  rw [hbase]
  exact norm_mollifierRowCLM_apply_le μ he (f s)

end
end EAS.Mild
#print axioms EAS.Mild.BoundedLimit.smooth_growth

