import EASD.ViscousFirstOrder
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

def limitCap (Z : StateSpace n (k+1)) := (1+n:ℝ)*sizeLimit Z

omit [NeZero n] in
theorem merge_density (H : W^{m,2}(ℝ^n)) (G : W^{1,1}(ℝ^n; ℝ)) {f : Pt n → ℝ}
    (hh : baseRepresentative H =ᵐ[volume] f)
    (hg : ⇑(G.val (baseIndex n 1)) =ᵐ[volume] f) :
    ∃ R : DensitySpace n m, ‖R‖ ≤ max ‖H‖ ‖G‖ ∧ ⇑(massClass R) =ᵐ[volume] f := by
  let A : W^{m,2}(ℝ^n; ℝ) := VectorValued.scalarEquiv.symm H
  have ha : ⇑(A.val (baseIndex n m)) =ᵐ[volume] f := hh
  have hc : (A,G) ∈ densityGraph n m := by
    apply (mem_densityGraph_iff_ae _).mpr
    simp only [domainMeasure,TopologicalSpace.Opens.coe_top,Measure.restrict_univ]
    exact ha.trans hg.symm
  let R : DensitySpace n m := ⟨(A,G),hc⟩
  exact ⟨R,le_rfl,(massClass_ae R).trans hg⟩

theorem LocalExtraction.limit_state (hp : NonnegativeData Z) (s : Icc (0:ℝ) b.T) :
    ∃ W : StateSpace n (k+1), ‖W‖ ≤ limitCap Z ∧
      (⇑(massClass W.1) =ᵐ[volume] fun x => p.rho (x,s)) ∧
      (⇑W.2.val.1 =ᵐ[volume] fun x => p.velocity (x,s)) := by
  obtain ⟨H,hH,hh⟩ := p.limit_Hm hp s
  obtain ⟨G,hG,hg⟩ := p.limit_W11 s
  obtain ⟨V,hV,hv⟩ := p.limit_velocity_space s
  obtain ⟨R,hR,hr⟩ := merge_density H G hh hg
  have hle : sizeLimit Z ≤ limitCap Z := le_mul_of_one_le_left (sizeLimit_nonneg Z)
    (le_add_of_nonneg_right (Nat.cast_nonneg _))
  have hd : ‖R‖ ≤ limitCap Z := hR.trans (max_le (hH.trans hle) hG)
  exact ⟨(R,V),max_le hd (hV.trans hle),hr,hv⟩

structure BoundedLimit (p : LocalExtraction b) where
  W : Icc (0:ℝ) b.T → StateSpace n (k+1)
  bound : ∀ s, ‖W s‖ ≤ limitCap Z
  density : ∀ s, ⇑(massClass (W s).1) =ᵐ[volume] fun x => p.rho (x,s)
  velocity : ∀ s, ⇑(W s).2.val.1 =ᵐ[volume] fun x => p.velocity (x,s)

theorem LocalExtraction.bounded (hp : NonnegativeData Z) : Nonempty (BoundedLimit p) := by
  choose W hw hr hv using p.limit_state hp
  exact ⟨⟨W,hw,hr,hv⟩⟩

end
end EAS.Mild
#print axioms EAS.Mild.merge_density
#print axioms EAS.Mild.LocalExtraction.limit_state
#print axioms EAS.Mild.LocalExtraction.bounded

