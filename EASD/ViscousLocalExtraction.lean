import EASD.ViscousSimultaneous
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

theorem TimedFamily.vJet_bound (a : List (Fin n)) (ha : a.length ≤ 2) (i : Fin n) :
    ∃ B : ℝ, ∀ j z, ‖b.vJet a i j z‖ ≤ B := by
  obtain ⟨C,hC,h⟩ := article_velocity_W2Infinity
    (by push_cast; linarith : (n : ℝ) / 2 + 1 < (k+1 : ℕ))
  refine ⟨C*sizeLimit Z,?_⟩
  intro j z
  obtain ⟨V,hV,hv⟩ := h (b.U j z.2).2
  have hc := column_bound V _ ((eval_spatial (b.rep j).smoothV z.2).of_le (by simp))
    (hV.trans ((b.rep j).repV z.2)) a ha z.1
  exact (PiLp.norm_apply_le _ i).trans (hc.trans (hv.trans
    (mul_le_mul_of_nonneg_left ((norm_snd_le _).trans (b.cap j z.2)) hC)))

abbrev Words (n m : ℕ) := {a : List (Fin n) // a.length ≤ m}
abbrev JetIndex (n : ℕ) := Words n 1 ⊕ (Words n 2 × Fin n)

def TimedFamily.jet : JetIndex n → ℕ → Slab n b.T → ℝ
  | .inl a => b.rJet a.val
  | .inr (a,i) => b.vJet a.val i

structure LocalExtraction (b : TimedFamily hk hs hd μ Z) where
  φ : ℕ → ℕ
  mono : StrictMono φ
  g : JetIndex n → Slab n b.T → ℝ
  cont : ∀ i, Continuous (g i)
  conv : ∀ i K, IsCompact K → TendstoUniformlyOn (b.jet i ∘ φ) (g i) atTop K

theorem TimedFamily.extract : Nonempty (LocalExtraction b) := by
  have : Finite (Words n 1) := List.finite_length_le (Fin n) 1
  have : Finite (Words n 2) := List.finite_length_le (Fin n) 2
  have hh (i : JetIndex n) : Equicontinuous (b.jet i) ∧ ∃ C : ℝ, ∀ j z, ‖b.jet i j z‖ ≤ C := by
    rcases i with a | ⟨a,i⟩
    · exact b.density_jet a.val a.property
    · exact ⟨b.velocity_jet a.val a.property i,b.vJet_bound a.val a.property i⟩
  obtain ⟨φ,hφ,g,hg⟩ := simultaneous b.jet hh
  exact ⟨⟨φ,hφ,g,fun i => (hg i).1,fun i => (hg i).2⟩⟩

end
end EAS.Mild
#print axioms EAS.Mild.TimedFamily.vJet_bound
#print axioms EAS.Mild.TimedFamily.extract

