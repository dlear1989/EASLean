import EASD.MildGrowth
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






open scoped Gradient Laplacian


variable [NeZero n] {T ε σ : ℝ} (hT : 0 ≤ T) (hk : (n : ℝ) < 2 * k)
    (u : Path (StateSpace n (k+1)) T)



variable (hm : (n : ℝ) < 2 * m)



variable (hs : 0 < σ) (hd : σ < n)
theorem rate_sum_bound (Z : StateSpace n (k+1)) {L P Q : ℝ} (hl : 0 ≤ L)
    (hp : 0 ≤ P) (hq : 0 ≤ Q) (h : coefficientSize hk Z ≤ L) :
    P * densityNormRate hk Z.2 (densityHGraphCLM Z.1) +
    Q * manuscriptVelocityRate (orderBound hk) Z.2 (densityHGraphCLM Z.1) (massClass Z.1) ≤
    ((2*P+3*Q)*L*multiplicityBound n k) * highSize Z := by
  obtain ⟨h1,h2⟩ := high_rates hk Z hl h
  exact (add_le_add (mul_le_mul_of_nonneg_left h1 hp)
    (mul_le_mul_of_nonneg_left h2 hq)).trans (by ring_nf; exact le_rfl)

include hs hd in
theorem high_growth {L : ℝ} (hl : 0 ≤ L) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {ε T : ℝ} (hT : 0 ≤ T), 0 ≤ ε →
      ∀ (u : Path (StateSpace n (k+1)) T) (p : Slab n k σ ε T),
        Higher hk p → Realizes p u → (∀ t, coefficientSize hk (u t) ≤ L) →
        ∀ t : Icc (0:ℝ) T, highSize (u t) ≤ highSize (u ⟨0,le_rfl,hT⟩) * Real.exp (K*t.val) := by
  obtain ⟨P,hP,h1⟩ := density_exact hk
  obtain ⟨Q,hQ,h2⟩ := velocity_exact hk hs hd
  let K := (2*P+3*Q)*L*multiplicityBound n k
  have hK : 0 ≤ K := by unfold K multiplicityBound; positivity
  refine ⟨K,hK,fun {ε T} hT hε w p q he hb => ?_⟩
  let F := fun s => ‖densityCurve hT w s‖
  let G := fun s => top (curve hT w s).2
  have hf : Continuous F := (curve_components hT w).2.1.norm
  have hg : Continuous G := top_continuous.comp (curve_components hT w).1
  have eqf (s : ℝ) (ht : s ∈ Icc 0 T) : F s = ‖p.S s‖ := by
    have hh := (he ⟨s,ht⟩).2.1
    unfold F densityCurve
    rw [show curve hT w s = w ⟨s,ht⟩ from curve_apply hT w ⟨s,ht⟩]
    exact congrArg norm hh.symm
  have eqg (s : ℝ) (ht : s ∈ Icc 0 T) : G s = top (p.U s) := by
    unfold G
    rw [show curve hT w s = w ⟨s,ht⟩ from curve_apply hT w ⟨s,ht⟩]
    exact congrArg top (he ⟨s,ht⟩).1.symm
  have h0 : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,hT⟩
  have ha := two_rates (T := T) hK hf hg
    ((continuousOn_const (c := P)).mul (densityNormRate_continuousOn hk p.cu p.cs))
    ((continuousOn_const (c := Q)).mul (manuscriptVelocityRate_continuous (orderBound hk) p.cu p.cs p.cr))
    (fun s ht => by rw [eqf s ht,eqf 0 h0]; exact h1 hε p q s ht)
    (fun s ht => by rw [eqg s ht,eqg 0 h0]; exact h2 hε p q s ht)
    (fun s ht => by
      obtain ⟨hu,hr,hmass,_⟩ := he ⟨s,ht⟩
      change p.U s = _ at hu
      change p.S s = _ at hr
      change p.r s = _ at hmass
      simp only [Pi.mul_apply,hu,hr,hmass,F,G,densityCurve,
        show curve hT w s = w ⟨s,ht⟩ from curve_apply hT w ⟨s,ht⟩]
      exact rate_sum_bound hk _ hl hP hQ (hb ⟨s,ht⟩))
  intro t
  have hh := ha t.val t.property
  unfold F G densityCurve at hh
  rw [curve_apply,show curve hT w 0 = w ⟨0,h0⟩ from curve_apply hT w ⟨0,h0⟩] at hh
  exact hh

end
end EAS.Mild
#print axioms EAS.Mild.rate_sum_bound
#print axioms EAS.Mild.high_growth