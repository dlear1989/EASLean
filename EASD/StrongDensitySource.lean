import EASD.StrongDensityField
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

def advPair (A : Fin n → W^{1,∞}(ℝ^n)) (R : W^{m,2}(ℝ^n)) (φ : Test n) :=
  ∑ j : Fin n, testedProductCLM ∞ 2 2 φ (wholeSpaceRowCLM ∞ ((A j).val (baseIndex n 1)))
    (sobolevWordVolumeCLM [j] R)

def densityPair (A : Fin n → W^{1,∞}(ℝ^n)) (R Q : W^{m,2}(ℝ^n)) (φ : Test n) :=
  -advPair A R φ - testPairing 2 φ (sobolevWordVolumeCLM [] Q)

def IsCommRow (A : Fin n → W^{1,∞}(ℝ^n)) (R : W^{m,2}(ℝ^n)) (a : DerivIndex n m)
    (W : HeatLp n 2 ℝ) : Prop :=
  ∀ φ : Test n, testPairing 2 φ W = ∑ j : Fin n, densityTransportClasses
    (wholeSpaceRowCLM ∞ ((A j).val (baseIndex n 1)))
    (wholeSpaceRowCLM ∞ ((A j).val (singleDerivIndex n j))) R a.toList j φ

omit [NeZero n] in
theorem density_source_pair (A : Fin n → W^{1,∞}(ℝ^n)) (R Q : W^{m,2}(ℝ^n))
    (a : DerivIndex n m) (W : HeatLp n 2 ℝ) (hw : IsCommRow A R a W) (φ : Test n) :
    transportPair A (R.val a) φ + rowTest φ (-toDomain W - Q.val a) =
      (-1:ℝ)^a.toList.length * densityPair A R Q (VectorValued.iteratedPartialDerivTest a.toList φ) := by
  have he : rowTest φ (toDomain W) = testPairing 2 φ W := by
    exact congrArg (testPairing 2 φ) (Lp.ext ((toVolume_ae _).trans (toDomain_ae _)))
  rw [map_sub,map_neg,he,hw φ,word_pair Q]
  simp only [transportPair,row_mul_pair,densityPair,advPair,densityTransportClasses,word_row,
    Finset.sum_add_distrib,← Finset.mul_sum]
  ring

theorem BoundedLimit.density_sources (a : DerivIndex n (k+1)) :
    ∃ B : ℝ, ∀ t, ∃ (Q : W^{k+1,2}(ℝ^n)) (g : Row2 n), ‖g‖ ≤ B ∧
      DensityDivergenceProduct (orderBound hk) (w.state t).2 (w.rH t) Q ∧
      ∀ φ : Test n, transportPair (w.field t) (w.rRow a t) φ + rowTest φ g =
        (-1:ℝ)^a.toList.length * densityPair (w.field t) (w.rH t) Q
          (VectorValued.iteratedPartialDerivTest a.toList φ) := by
  have hM : 0 ≤ limitCap Z := (norm_nonneg _).trans (w.rH_bound 0)
  obtain ⟨B,_,hb⟩ := density_caps hk hM
  obtain ⟨C,hC,hc⟩ := density_commutator_vector_estimate hk
  obtain ⟨D,hD,hd⟩ := density_divergence_graph_estimate (Nat.succ_pos k) (orderBound hk)
  refine ⟨C*B+D*B,fun t => ?_⟩
  have hu := (norm_snd_le (w.state t)).trans (w.bound _)
  have hh := hb (w.state t).2 (w.rH t) hu (w.rH_bound t)
  obtain ⟨Q,hq,hQ⟩ := hd (w.rH t) (w.state t).2
  obtain ⟨W,hw,hW⟩ := hc (w.state t).2 (w.rH t) a.toList a.toList_length_le
  refine ⟨Q,-toDomain W - Q.val a,?_,hq,?_⟩
  · apply (norm_sub_le _ _).trans
    rw [norm_neg,toDomain.norm_map]
    exact add_le_add (hW.trans (mul_le_mul_of_nonneg_left hh.1 hC))
      ((wkpCoordinateCLM_norm_le a Q).trans (hQ.trans (mul_le_mul_of_nonneg_left hh.2 hD)))
  · apply density_source_pair
    intro φ
    rw [w.field_eq]
    simp only [densityVelocityCoefficients_base,densityVelocityCoefficients_deriv]
    exact hw φ

end
end EAS.Mild
#print axioms EAS.Mild.density_source_pair
#print axioms EAS.Mild.BoundedLimit.density_sources

