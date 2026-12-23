import EASD.StrongDQLipschitz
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
set_option maxHeartbeats 250000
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

open SobolevSpace.GraphSpace.DifferenceQuotient
omit [NeZero n] in
theorem dq_sum (D : Fin n → Pt n → ℝ) (r : Pt n → ℝ) {M : ℝ} (A B : ℝ≥0)
    (hr : Integrable r ∧ (∫ x, ‖r x‖) ≤ M)
    (hd : ∀ j, Integrable (D j) ∧ (∫ x, D j x) ≤ M) :
    let F := fun x => (∑ j, D j x) * (A:ℝ) + ‖r x‖ * (B:ℝ)
    Integrable F ∧ (∫ x, F x) ≤ n*M*A + M*B := by
  have hs : Integrable (fun x => ∑ j, D j x) :=
    integrable_finsetSum Finset.univ (fun j _ => (hd j).1)
  have hl := hs.mul_const (A:ℝ)
  have hu := hr.1.norm.mul_const (B:ℝ)
  refine ⟨hl.add hu,?_⟩
  rw [integral_add hl hu,integral_mul_const,integral_mul_const,
    integral_finsetSum Finset.univ (fun j _ => (hd j).1)]
  have he : (∑ j, ∫ x, D j x) ≤ n*M := by
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
      Finset.sum_le_sum (s:=Finset.univ) (fun j _ => (hd j).2)
  exact add_le_add (mul_le_mul_of_nonneg_right he A.coe_nonneg)
    (mul_le_mul_of_nonneg_right hr.2 B.coe_nonneg)

omit [NeZero n] in
theorem dq_integral_aux (i : Fin n) {h : ℝ} (hh : 0 < h) (r : Pt n → ℝ)
    {v : Pt n → Pt n} {A B : ℝ≥0} (hu : LipschitzWith A v) (hv : LipschitzWith B (PDE.divergence v))
    {M : ℝ} (hr : Integrable r ∧ (∫ x, ‖r x‖) ≤ M)
    (hd : ∀ j, Integrable (fun x => ‖PDE.partialDeriv j r x‖) ∧ (∫ x, ‖PDE.partialDeriv j r x‖) ≤ M) :
    ∃ G : Pt n → ℝ, Integrable G ∧ (∫ x, G x) ≤ (n*M)*A + M*B ∧
      ∀ x, ‖sourceDQ i h r v x‖ ≤ G x := by
  let D := fun j x => ‖PDE.partialDeriv j r x‖
  let F := fun x => (∑ j, D j x) * A + ‖r x‖ * B
  have hi := dq_sum D r A B hr hd
  let y := coordinateStep i h
  have hiF : Integrable F := hi.1
  have ht := (measurePreserving_add_right (volume : Measure (Pt n)) y).integrable_comp_of_integrable hiF
  refine ⟨fun x => F (x+y),ht,?_,?_⟩
  · rw [integral_add_right_eq_self F y]
    exact hi.2
  · intro x
    apply (sourceDQ_le i hh r hu hv x).trans
    exact add_le_add (mul_le_mul_of_nonneg_right
      (PDE.norm_fderiv_le_sum_norm_partialDeriv r (x+y)) A.coe_nonneg) le_rfl

include w in
theorem BoundedLimit.dq_majorant :
    ∃ C : ℝ, ∀ i : Fin n, ∀ h : ℝ, 0 < h → ∀ t : ℝ, ∃ G : Pt n → ℝ,
      Integrable G ∧ (∫ x, G x) ≤ C ∧ ∀ x,
      ‖sourceDQ i h (liftSlab b.ht.le p.rho t) (liftSlab b.ht.le p.velocity t) x‖ ≤ G x := by
  obtain ⟨A,B,hAB⟩ := w.dq_lipschitz
  refine ⟨(n * limitCap Z) * A + limitCap Z * B,fun i h hh t => ?_⟩
  let r := liftSlab b.ht.le p.rho t
  apply dq_integral_aux i hh r (hAB t).1 (hAB t).2
  · have hp := density_L1_representative (massClass (w.state t).1) r (w.density _)
    exact ⟨hp.1,hp.2.le.trans ((mass_norm (w.state t).1).trans ((norm_fst_le (w.state t)).trans (w.bound _)))⟩
  · intro j
    have hq := density_L1_representative (w.rGrad j t) (PDE.partialDeriv j r) (w.rGrad_ae j t)
    exact ⟨hq.1.abs,hq.2.le.trans (w.rGrad_cap j t)⟩

end
end EAS.Mild
#print axioms EAS.Mild.dq_integral_aux
#print axioms EAS.Mild.BoundedLimit.dq_majorant
#print axioms EAS.Mild.dq_sum

