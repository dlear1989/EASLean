import EASD.ViscousLimitDerivative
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

theorem slice_partial (f : ℕ → Pt n → ℝ) (g : Words n m → Slab n T → ℝ)
    (s : Icc (0:ℝ) T) (hf : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (f j))
    (h : ∀ a : Words n m, ∀ K, IsCompact K →
      TendstoUniformlyOn (fun j => iteratedPartialDeriv a.val (f j))
        (fun x => g a (x,s)) atTop K)
    (a : List (Fin n)) (ha : a.length < m) (x : Pt n) :
    HasFDerivAt (fun y => g ⟨a,ha.le⟩ (y,s))
      (columnsD (fun i => g ⟨i::a,ha⟩ (x,s))) x := by
  apply limit_partial (fun j => iteratedPartialDeriv a (f j)) _
    (fun i y => g ⟨i::a,ha⟩ (y,s))
    (fun j => (contDiff_top_iteratedPartialDeriv (hf j) a).differentiable (by simp))
    (fun y => (h ⟨a,ha.le⟩ _ (isCompact_singleton (x:=y))).tendsto_at (mem_singleton y))
  exact fun i => h ⟨i::a,ha⟩

theorem identify_jet (f : ℕ → Pt n → ℝ) (g : Words n m → Slab n T → ℝ)
    (s : Icc (0:ℝ) T) (hf : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (f j))
    (h : ∀ a : Words n m, ∀ K, IsCompact K →
      TendstoUniformlyOn (fun j => iteratedPartialDeriv a.val (f j))
        (fun x => g a (x,s)) atTop K)
    (a : List (Fin n)) (ha : a.length ≤ m) :
    iteratedPartialDeriv a (fun x => g ⟨[],Nat.zero_le m⟩ (x,s)) =
      fun x => g ⟨a,ha⟩ (x,s) := by
  induction a with
  | nil => rfl
  | cons i a ih =>
    have hh : a.length < m := ha
    funext x
    rw [iteratedPartialDeriv,ih hh.le,PDE.partialDeriv,(slice_partial f g s hf h a hh x).fderiv]
    exact columnsD_single _ _

end
end EAS.Mild
#print axioms EAS.Mild.slice_partial
#print axioms EAS.Mild.identify_jet

