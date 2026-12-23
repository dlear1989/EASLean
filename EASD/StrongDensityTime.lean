import EASD.StrongDensityPair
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
theorem tested_cont (φ : Test n) {F : ℝ → Pt n → ℝ} (hc : Continuous F.uncurry) :
    Continuous (tested φ F) := by
  apply continuousOn_univ.mp
  apply continuousOn_integral_of_compact_support (f:=fun t x => φ x * F t x) φ.hasCompactSupport
  · exact ((φ.contDiff.continuous.comp continuous_snd).mul hc).continuousOn
  · intro t x _ hx
    rw [image_eq_zero_of_notMem_tsupport hx,zero_mul]

theorem BoundedLimit.rEquation (a : DerivIndex n (k+1)) :
    ∃ K, w.RowEquation (w.rRow a) K := by
  obtain ⟨B,hB⟩ := w.density_sources a
  choose Q g hg hq hh using hB
  have he (φ : Test n) : w.rowRhs (w.rRow a) g φ = fun t =>
      (-1:ℝ)^a.toList.length * tested (VectorValued.iteratedPartialDerivTest a.toList φ)
        (liftSlab b.ht.le (transportR p.rho p.velocity)) t := by
    funext t
    exact (hh t φ).trans (congrArg (_ * ·) (w.density_pair t (Q t) (hq t) _))
  apply w.equation_of_transport (f:=w.rRow a)
    (fun t => (wkpCoordinateCLM_norm_le a (w.rH t)).trans (w.rH_bound t)) hg
  · intro φ
    rw [he]
    exact continuous_const.mul (tested_cont _ (lift_cont b.ht.le p.transport_limit.cont))
  · intro φ t ht
    simp only [w.rRow_pair,he]
    let ψ := VectorValued.iteratedPartialDerivTest a.toList φ
    exact (p.tested_limit (ψ.contDiff.of_le (by simp)) ψ.hasCompactSupport ht).const_mul _

theorem BoundedLimit.density_continuous (hp : NonnegativeData Z) :
    Continuous (fun t : Icc (0:ℝ) b.T => densityHGraphCLM (w.W t).1) := by
  have he (t : Icc (0:ℝ) b.T) : densityHGraphCLM (w.W t).1 = w.rH t := by
    unfold BoundedLimit.rH BoundedLimit.state
    rw [projIcc_val]
    rfl
  simp_rw [he]
  exact w.strong_density hp w.rEquation

end
end EAS.Mild
#print axioms EAS.Mild.tested_cont
#print axioms EAS.Mild.BoundedLimit.rEquation
#print axioms EAS.Mild.BoundedLimit.density_continuous

