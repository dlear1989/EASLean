import EASD.StrongRowLimit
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

omit [NeZero n] in
theorem recover_vector (v : HeatLp n 2 (Pt n)) :
    v = ∑ i, (injectAxis i).compLp (toVolume (vProject i v)) := by
  let L : Fin n → Pt n →L[ℝ] ℝ := fun i => EuclideanSpace.proj i
  have hh : ∀ᵐ x ∂volume, ∀ i, (injectAxis i).compLp (toVolume (vProject i v)) x =
      injectAxis i (v x i) := by
    apply ae_all_iff.mpr
    intro i
    have he : toVolume (vProject i v) = (L i).compLp v := by
      change toVolume (toDomain ((L i).compLp v)) = _
      exact Lp.ext ((toVolume_ae _).trans (toDomain_ae _))
    rw [he]
    filter_upwards [(injectAxis i).coeFn_compLp ((L i).compLp v),
      (L i).coeFn_compLp v] with x hx hy
    exact hx.trans (congrArg (injectAxis i) hy)
  apply Lp.ext
  filter_upwards [Lp.coeFn_finsetSum Finset.univ
    (fun i => (injectAxis i).compLp (toVolume (vProject i v))),hh] with x hx he
  rw [hx,Finset.sum_apply]
  simp_rw [he]
  exact (sum_axes _).symm

theorem BoundedLimit.strong_density (hp : NonnegativeData Z)
    (hr : ∀ a, ∃ K, w.RowEquation (w.rRow a) K) :
    Continuous (fun t : Icc (0:ℝ) b.T => w.rH t) := by
  let D := fun t : Icc (0:ℝ) b.T => fun a => w.rRow a t
  apply continuous_induced_rng.mpr
  apply (PiLp.homeomorph 2 (fun _ : DerivIndex n (k+1) => Row2 n)).symm.continuous.comp (f:=D)
  apply continuous_pi
  intro a
  exact continuousOn_iff_continuous_domRestrict.mp (w.strong_row
    (fun t => (wkpCoordinateCLM_norm_le a (w.rH t)).trans (w.rH_bound t))
    (w.rRow_weak hp a) (hr a).choose_spec)

theorem BoundedLimit.strong_top (hu : ∀ a i, ∃ K, w.RowEquation (w.uRow a i) K)
    (a : Fin (k+2) → Fin n) : Continuous (fun t : Icc (0:ℝ) b.T => w.topU a t) := by
  rw [show (fun t : Icc (0:ℝ) b.T => w.topU a t) =
    (fun t : Icc (0:ℝ) b.T => ∑ i, (injectAxis i).compLp (toVolume (w.uRow a i t)))
    from funext fun _ => recover_vector _]
  apply continuous_finsetSum
  intro i _
  have hh := w.strong_row (fun t => ((vProject i).le_opNorm (w.topU a t)).trans
    (mul_le_mul_of_nonneg_left (w.topU_bound a t) (vProject i).opNorm_nonneg))
    (w.uRow_weak a i) (hu a i).choose_spec
  exact ((injectAxis i).compLpL 2 volume).continuous.comp
    (toVolume.continuous.comp (continuousOn_iff_continuous_domRestrict.mp hh))

end
end EAS.Mild
#print axioms EAS.Mild.recover_vector
#print axioms EAS.Mild.BoundedLimit.strong_density
#print axioms EAS.Mild.BoundedLimit.strong_top

