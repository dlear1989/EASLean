import EASD.HighVelocityRow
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

open SobolevSpace.VectorValued

private theorem sum_rows {ι : Type} [Fintype ι] {f g : ι → ℝ} {a b : ℝ}
    (h : ∀ i, f i ≤ g i + a*b) :
    ∑ i, f i ≤ ∑ i, g i + Fintype.card ι * a * b := by
  have H := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h i)
  simpa only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    mul_assoc] using H

variable (μ : Mollifier n)
include hk hs hd μ
theorem quad_integral (hl : 0 ≤ L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Y : StateSpace n (k+1)} {b : TimedFamily hk hs hd μ Y}
      {p : LocalExtraction b} (w : BoundedLimit p), NonnegativeData Y →
      ∀ t ∈ Icc (0:ℝ) b.T, (∀ s ∈ Ioo (0:ℝ) t, coefficientSize hk (w.state s) ≤ L) →
      quad (w.state t) ≤ quad (w.state 0) + C * accum (fun s => highSize (w.state s)^2) t := by
  obtain ⟨A,hA,h⟩ := density_row_growth hk hs hd μ hl
  obtain ⟨B,hB,g⟩ := velocity_row_growth hk hs hd μ hl
  refine ⟨Fintype.card (DerivIndex n (k+1)) * A +
    Fintype.card (Sym (Fin n) (k+2)) * (Fintype.card (Fin n) * B),by positivity,?_⟩
  intro Y b p w hp t ht hb
  have hr := sum_rows (h w hp t ht hb)
  have hu := sum_rows (fun a : Sym (Fin n) (k+2) => sum_rows (g w hp t ht hb (word a)))
  rw [w.rrow_sq,w.rrow_sq] at hr
  rw [w.urow_sq,w.urow_sq] at hu
  unfold quad
  exact (add_le_add (add_le_add_right hr 1) hu).trans (le_of_eq (by ring))

end
end EAS.Mild
#print axioms EAS.Mild.quad_integral

