import EASD.ViscousLocalC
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

def TimedFamily.rho (j : ℕ) (z : Slab n b.T) := (b.rep j).R z.1 z.2
def TimedFamily.vel (j : ℕ) (z : Slab n b.T) := (b.rep j).V z.1 z.2
def LocalExtraction.rho := p.g (.inl ⟨[],by simp⟩)
def LocalExtraction.vel (i : Fin n) := p.g (.inr (⟨[],by simp⟩,i))

theorem LocalExtraction.density_limit : LocalC 1 (b.rho ∘ p.φ) p.rho :=
  localC_of_jets _ (fun a : Words n 1 => p.g (.inl a))
    (fun j s => eval_spatial (b.rep (p.φ j)).smoothR s)
    (fun a => p.cont (.inl a)) (fun a => p.conv (.inl a))

theorem LocalExtraction.velocity_limit (i : Fin n) :
    LocalC 2 (fun j z => b.vel (p.φ j) z i) (p.vel i) := by
  let L : Pt n →L[ℝ] ℝ := EuclideanSpace.proj i
  apply localC_of_jets _ (fun a : Words n 2 => p.g (.inr (a,i)))
    (fun j s => L.contDiff.comp (eval_spatial (b.rep (p.φ j)).smoothV s))
    (fun a => p.cont (.inr (a,i)))
  intro a K hK
  have he : (fun j => slabPartial a.val (fun z => b.vel (p.φ j) z i)) =
      b.jet (.inr (a,i)) ∘ p.φ := by
    funext j z
    exact congrFun (map_partials L (eval_spatial (b.rep (p.φ j)).smoothV z.2) a.val) z.1
  rw [he]
  exact p.conv _ K hK

theorem LocalExtraction.viscosity : Tendsto (b.e ∘ p.φ) atTop (𝓝 0) :=
  b.tend.comp p.mono.tendsto_atTop

theorem local_convergence (Z : StateSpace n (k+1)) (hp : NonnegativeData Z) :
    ∃ b : TimedFamily hk hs hd μ Z, ∃ p : LocalExtraction b,
      Tendsto (b.e ∘ p.φ) atTop (𝓝 0) ∧ LocalC 1 (b.rho ∘ p.φ) p.rho ∧
      ∀ i, LocalC 2 (fun j z => b.vel (p.φ j) z i) (p.vel i) := by
  let b := Classical.choice (timed_family hk hs hd μ Z hp)
  let p := Classical.choice b.extract
  exact ⟨b,p,p.viscosity,p.density_limit,p.velocity_limit⟩

end
end EAS.Mild
#print axioms EAS.Mild.LocalExtraction.density_limit
#print axioms EAS.Mild.LocalExtraction.velocity_limit
#print axioms EAS.Mild.LocalExtraction.viscosity
#print axioms EAS.Mild.local_convergence

