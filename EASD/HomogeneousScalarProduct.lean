import EASD.FrequencyGraphSplit
import PDE.Spaces.Sobolev.Calculus.Product.Algebra
import PDE.Spaces.Sobolev.Calculus.Product.WholeSpaceMultiplier

open MeasureTheory SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal Sobolev

namespace EAS.MixedSobolev
noncomputable section

/-- The actual product of Hm density with bounded homogeneous velocity belongs
to Hm. The low factor is WmInfinity and the high factor is Hk; the velocity
itself is not assumed to be in L². -/
theorem exists_scalar_Hm_product {n m k : ℕ} [NeZero n]
    (hm : (n : ℝ) < 2 * m) (hmk : m ≤ k)
    (R : W^{m,2}(ℝ^n)) (U : VelocitySpace n k ℝ) :
    ∃ Q : W^{m,2}(ℝ^n), baseRepresentative Q =ᵐ[volume]
      fun x => baseRepresentative R x * U.val.1 x := by
  have hv (j : Fin n) : SobolevSpace.VectorValued.HasWeakDerivativeOn ⊤
      (List.replicate k j) U.val.1 (U.val.2 (fun _ => j)) := by
    have h := (mem_graph_iff_weak U.val).mp U.property (fun _ => j)
    simpa only [List.ofFn_const] using h
  obtain ⟨L, H, hsplit⟩ := EAS.HomogeneousEmbedding.real_frequency_graph_split
    (m := m) U.val.1 (fun j => U.val.2 (fun _ => j)) hv
  let Hm : W^{m,2}(ℝ^n) := lowerOrderCLM hmk H
  let Ql := wkMultiplication m L R
  let Qh := multiplication hm Hm R
  refine ⟨Ql + Qh, ?_⟩
  have hadd := baseRepresentative_add_ae Ql Qh
  have hlow := wkMultiplication_base_ae m L R
  have hhigh := multiplication_ae hm Hm R
  simp only [domainMeasure, Measure.restrict_univ] at hadd
  have hHm : baseRepresentative Hm = baseRepresentative H := baseRepresentative_lowerOrderCLM hmk H
  filter_upwards [hadd, hlow, hhigh, hsplit] with x hx hl hh hs
  rw [hx, hl, hh, hHm, hs]
  ring

end
end EAS.MixedSobolev

#print axioms EAS.MixedSobolev.exists_scalar_Hm_product
