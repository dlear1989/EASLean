import EASD.HighVelocitySource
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

open scoped NNReal
variable {T : ℝ}

variable [NeZero n] {σ S L : ℝ} {Z : StateSpace n (k+1)}
    (hk : (n : ℝ) < 2 * k) (hs : 0 < σ) (hd : σ < n)

theorem density_high_pair {L : ℝ} (hl : 0 ≤ L)
    (Y : StateSpace n (k+1)) (h : coefficientSize hk Y ≤ L) :
    let U := Y.2
    let R := densityHGraphCLM Y.1
    let H := multiplicityBound n k * highSize Y
    weakJacobianSize (orderBound hk) U * ‖R‖ + densityGradientSize hk R * topWordEnergy U ≤
      2*L*H ∧
    weakJacobianSize (orderBound hk) U * ‖R‖ +
      ‖densityBoundedClass (orderBound hk) R‖ * topWordEnergy U ≤ 2*L*H := by
  obtain ⟨hj,hg,_,_,_⟩ := low_bounds hk Y h
  obtain ⟨_,ht,hr,_⟩ := high_majorants Y
  have hj' : weakJacobianSize (orderBound hk) Y.2 ≤ L :=
    (le_add_of_le_of_nonneg (le_add_of_nonneg_right (norm_nonneg _)) (norm_nonneg _)).trans hj
  have hn : 0 ≤ densityGradientSize hk (densityHGraphCLM Y.1) :=
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  have h1 := mul_le_mul hj' hr (norm_nonneg _) hl
  have h2 := mul_le_mul ((le_add_of_nonneg_right (norm_nonneg _)).trans hg) ht (Real.sqrt_nonneg _) hl
  have h3 := mul_le_mul ((le_add_of_nonneg_left hn).trans hg) ht (Real.sqrt_nonneg _) hl
  dsimp only
  constructor <;> linarith only [h1,h2,h3]

theorem density_high_source {L : ℝ} (hl : 0 ≤ L) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {σ : ℝ} {hs : 0 < σ} {hd : σ < n} {μ : Mollifier n}
      {Y : StateSpace n (k+1)} {b : TimedFamily hk hs hd μ Y} {p : LocalExtraction b}
      (w : BoundedLimit p) (a : DerivIndex n (k+1)),
    ∃ R : ℝ, ∀ t, ∃ (Q : W^{k+1,2}(ℝ^n)) (g : Row2 n), ‖g‖ ≤ R ∧
      (coefficientSize hk (w.state t) ≤ L → ‖g‖ ≤ B * highSize (w.state t)) ∧
      DensityDivergenceProduct (orderBound hk) (w.state t).2 (w.rH t) Q ∧
      ∀ φ : Test n, transportPair (w.field t) (w.rRow a t) φ + rowTest φ g =
        (-1:ℝ)^a.toList.length * densityPair (w.field t) (w.rH t) Q
          (VectorValued.iteratedPartialDerivTest a.toList φ) := by
  obtain ⟨C,hC,hc⟩ := density_commutator_vector_estimate hk
  obtain ⟨D,hD,hdiv⟩ := density_divergence_graph_estimate (Nat.succ_pos k) (orderBound hk)
  refine ⟨(C+D)*2*L*multiplicityBound n k,by unfold multiplicityBound; positivity,?_⟩
  intro σ hs hd μ Y b p w a
  have hM : 0 ≤ limitCap Y := (norm_nonneg _).trans (w.rH_bound 0)
  obtain ⟨B,_,hb⟩ := density_caps hk hM
  refine ⟨C*B+D*B,fun t => ?_⟩
  have hu := (norm_snd_le (w.state t)).trans (w.bound _)
  have hh := hb (w.state t).2 (w.rH t) hu (w.rH_bound t)
  obtain ⟨Q,hq,hQ⟩ := hdiv (w.rH t) (w.state t).2
  obtain ⟨W,hw,hW⟩ := hc (w.state t).2 (w.rH t) a.toList a.toList_length_le
  refine ⟨Q,-toDomain W - Q.val a,?_,?_,hq,?_⟩
  · apply (norm_sub_le _ _).trans
    rw [norm_neg,toDomain.norm_map]
    exact add_le_add (hW.trans (mul_le_mul_of_nonneg_left hh.1 hC))
      ((wkpCoordinateCLM_norm_le a Q).trans (hQ.trans (mul_le_mul_of_nonneg_left hh.2 hD)))
  · intro j
    have hc' := density_high_pair hk hl _ j
    apply (norm_sub_le _ _).trans
    rw [norm_neg,toDomain.norm_map]
    exact (add_le_add (hW.trans (mul_le_mul_of_nonneg_left hc'.1 hC))
      ((wkpCoordinateCLM_norm_le a Q).trans (hQ.trans (mul_le_mul_of_nonneg_left hc'.2 hD)))).trans
        (le_of_eq (by ring))
  · apply density_source_pair
    intro φ
    rw [w.field_eq]
    simp only [densityVelocityCoefficients_base,densityVelocityCoefficients_deriv]
    exact hw φ

end
end EAS.Mild
#print axioms EAS.Mild.density_high_pair
#print axioms EAS.Mild.density_high_source

