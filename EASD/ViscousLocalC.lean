import EASD.ViscousSliceRegularity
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

def slabPartial (a : List (Fin n)) (f : Slab n T → ℝ) (z : Slab n T) :=
  iteratedPartialDeriv a (fun x => f (x,z.2)) z.1

structure LocalC (m : ℕ) (f : ℕ → Slab n T → ℝ) (g : Slab n T → ℝ) : Prop where
  regular : ∀ s, ContDiff ℝ m (fun x => g (x,s))
  joint : ∀ a : List (Fin n), a.length ≤ m → Continuous (slabPartial a g)
  conv : ∀ a : List (Fin n), a.length ≤ m → ∀ K : Set (Pt n), IsCompact K →
    TendstoUniformlyOn (fun j => slabPartial a (f j)) (slabPartial a g) atTop (K ×ˢ univ)

theorem localC_of_jets (f : ℕ → Slab n T → ℝ) (g : Words n m → Slab n T → ℝ)
    (hf : ∀ j s, ContDiff ℝ (⊤ : ℕ∞) (fun x => f j (x,s)))
    (hc : ∀ a, Continuous (g a))
    (h : ∀ a : Words n m, ∀ K, IsCompact K →
      TendstoUniformlyOn (fun j => slabPartial a.val (f j)) (g a) atTop K) :
    LocalC m f (g ⟨[],Nat.zero_le m⟩) := by
  let F := fun s j x => f j (x,s)
  have hs (s) (a : Words n m) (K) (hK : IsCompact K) :
      TendstoUniformlyOn (fun j => iteratedPartialDeriv a.val (F s j))
        (fun x => g a (x,s)) atTop K :=
    slice_convergence _ _ (h a) s K hK
  have he (a : List (Fin n)) (ha : a.length ≤ m) :
      slabPartial a (g ⟨[],Nat.zero_le m⟩) = g ⟨a,ha⟩ := by
    funext z
    exact congrFun (identify_jet (F z.2) g z.2 (fun j => hf j _) (hs z.2) a ha) z.1
  refine ⟨fun s => slice_regular (F s) g s (fun j => hf j _) hc (hs s) m [] (by simp),?_,?_⟩
  · intro a ha
    rw [he a ha]
    exact hc _
  intro a ha K hK
  rw [he a ha]
  exact h ⟨a,ha⟩ _ (hK.prod isCompact_univ)

end
end EAS.Mild
#print axioms EAS.Mild.localC_of_jets

