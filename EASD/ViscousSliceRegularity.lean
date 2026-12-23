import EASD.ViscousIdentify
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

theorem slice_regular (f : ℕ → Pt n → ℝ) (g : Words n m → Slab n T → ℝ)
    (s : Icc (0:ℝ) T) (hf : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (f j))
    (hc : ∀ a, Continuous (g a))
    (h : ∀ a : Words n m, ∀ K, IsCompact K →
      TendstoUniformlyOn (fun j => iteratedPartialDeriv a.val (f j))
        (fun x => g a (x,s)) atTop K)
    (r : ℕ) (a : List (Fin n)) (ha : a.length+r ≤ m) :
    ContDiff ℝ r (fun x => g ⟨a,by omega⟩ (x,s)) := by
  induction r generalizing a with
  | zero =>
    exact contDiff_zero.mpr ((hc _).comp (continuous_id.prodMk continuous_const))
  | succ r ih =>
    have hh : a.length < m := by omega
    have hd := slice_partial f g s hf h a hh
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv]
    refine ⟨fun x => (hd x).differentiableAt,by simp,?_⟩
    apply contDiff_clm_apply_iff.mpr
    intro v
    have he : (fun x => fderiv ℝ (fun y => g ⟨a,hh.le⟩ (y,s)) x v) =
        fun x => ∑ i : Fin n, v i • g ⟨i::a,hh⟩ (x,s) := by
      funext x
      rw [(hd x).fderiv]
      simp [columnsD]
    rw [he]
    exact ContDiff.sum (fun i _ => (ih (i::a) (by simp; omega)).const_smul (v i))

omit [NeZero n] in
theorem slice_convergence {F : Type*} [UniformSpace F] (f : ℕ → Slab n T → F)
    (g : Slab n T → F) (h : ∀ K, IsCompact K → TendstoUniformlyOn f g atTop K)
    (s : Icc (0:ℝ) T) (K : Set (Pt n)) (hK : IsCompact K) :
    TendstoUniformlyOn (fun j x => f j (x,s)) (fun x => g (x,s)) atTop K := by
  let p := fun x : Pt n => (x,s)
  have hc : Continuous p := continuous_id.prodMk continuous_const
  exact ((h (p '' K) (hK.image hc)).comp p).mono (subset_preimage_image p K)

end
end EAS.Mild
#print axioms EAS.Mild.slice_regular
#print axioms EAS.Mild.slice_convergence

