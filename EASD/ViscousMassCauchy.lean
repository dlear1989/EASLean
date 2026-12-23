import EASD.ViscousTailDistance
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

def TimedFamily.massPath (j : ℕ) : Path (Mass n) b.T :=
  ⟨b.mass j,massMap.continuous.comp (b.U j).continuous.fst⟩

theorem LocalExtraction.rho_conv (K : Set (Pt n)) (hK : IsCompact K) :
    TendstoUniformlyOn (b.rho ∘ p.φ) p.rho atTop (K ×ˢ univ) :=
  p.density_limit.conv [] (by simp) K hK

theorem LocalExtraction.mass_cauchy (hp : NonnegativeData Z) :
    CauchySeq (b.massPath ∘ p.φ) := by
  apply Metric.cauchySeq_iff.mpr
  intro e he
  obtain ⟨l,hl⟩ := (b.tight hp (show 0 < e/8 by positivity)).exists
  let R := (l:ℝ)+1
  let K := Metric.closedBall (0 : Pt n) (2*R)
  let V := volume.real K
  have hv : 0 ≤ V := measureReal_nonneg
  let d := e/4/(V+1)
  have hd : 0 < d := by unfold d; positivity
  have hd' : d*V ≤ e/4 := by
    apply (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hd.le).trans
    exact (div_mul_cancel₀ _ (by positivity : V+1 ≠ 0)).le
  obtain ⟨N,hN⟩ := Metric.uniformCauchySeqOn_iff.mp
    (p.rho_conv K (isCompact_closedBall _ _)).uniformCauchySeqOn d hd
  refine ⟨N,?_⟩
  intro i hi j hj
  apply lt_of_le_of_lt _ (half_lt_self he)
  apply (ContinuousMap.dist_le (half_pos he).le).mpr
  intro s
  refine (tail_distance (by unfold R; positivity : 0 < R)
    (b.mass_rep (p.φ i) s) (b.mass_rep (p.φ j) s)
    (d := d) (fun x hx => (hN i hi j hj (x,s) ⟨hx,mem_univ _⟩).le)).trans ?_
  exact (add_le_add hd' (add_le_add (hl _ _).le (hl _ _).le)).trans_eq (by ring)

end
end EAS.Mild
#print axioms EAS.Mild.TimedFamily.massPath
#print axioms EAS.Mild.LocalExtraction.rho_conv
#print axioms EAS.Mild.LocalExtraction.mass_cauchy

