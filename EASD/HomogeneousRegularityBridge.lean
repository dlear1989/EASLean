import EASD.HomogeneousRegularity
import EASD.HomogeneousUniformBridge

open MeasureTheory SobolevSpace.VectorValued
open scoped ENNReal SchwartzMap

namespace EAS.HomogeneousEmbedding
noncomputable section

/-- The spatial regularity of the actual finite-dimensional velocity, assembled
from scalar Fourier representatives. -/
theorem velocity_regular_representative {n k r : ℕ} [NeZero n]
    (hk : (n : ℝ) < 2 * ((k : ℝ) - r))
    (U : EAS.MixedSobolev.VelocitySpace n k (Point n)) :
    ∃ b : Point n → Point n, UniformContinuous b ∧ ContDiff ℝ r b ∧
      (U.val.1 : Point n → Point n) =ᵐ[volume] b := by
  have hcoord (i : Fin n) : ∃ b : Point n → ℝ,
      UniformContinuous b ∧ ContDiff ℝ r b ∧
        (fun x => U.val.1 x i) =ᵐ[volume] b := by
    let L : Point n →L[ℝ] ℂ := Complex.ofRealCLM.comp (EuclideanSpace.proj i)
    let v : Fin n → Lp (Point n) 2 (volume : Measure (Point n)) :=
      fun j => U.val.2 (fun _ => j)
    have hv (j : Fin n) : HasWeakDerivativeOn ⊤ (List.replicate k j) U.val.1 (v j) := by
      have h := (EAS.MixedSobolev.mem_graph_iff_weak U.val).mp U.property (fun _ => j)
      simpa only [List.ofFn_const] using h
    obtain ⟨b, hb, hbr, hae⟩ := bounded_homogeneous_regular hk (L.compLp U.val.1)
      (fun j => L.compLp (v j)) (fun j => mapped_weak_derivative L _ _ _ (hv j))
    refine ⟨fun x => (b x).re, Complex.reCLM.uniformContinuous.comp hb,
      Complex.reCLM.contDiff.comp hbr, ?_⟩
    filter_upwards [hae, L.coeFn_compLp U.val.1] with x hx hy
    exact congrArg Complex.re (hy.symm.trans hx)
  choose b hb hbr hae using hcoord
  let w : Point n → Point n := fun x => WithLp.toLp 2 (fun j => b j x)
  have hw : UniformContinuous w :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm.toContinuousLinearMap.uniformContinuous.comp
      (uniformContinuous_pi.mpr hb)
  have hwr : ContDiff ℝ r w :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm.contDiff.comp
      (contDiff_pi.mpr hbr)
  refine ⟨w, hw, hwr, ?_⟩
  filter_upwards [ae_all_iff.mpr hae] with x hx
  ext j
  exact hx j

/-- The manuscript's condition m>n/2+1 supplies a C² representative for its
velocity data in L∞ ∩ dotH^{m+1}. This is a regularity statement, not an
existence theorem for the Euler-alignment equation. -/
theorem article_velocity_C2 {n m : ℕ} [NeZero n] (hm : (n : ℝ) / 2 + 1 < m)
    (U : EAS.MixedSobolev.VelocitySpace n (m + 1) (Point n)) :
    ∃ b : Point n → Point n, UniformContinuous b ∧ ContDiff ℝ 2 b ∧
      (U.val.1 : Point n → Point n) =ᵐ[volume] b := by
  apply velocity_regular_representative (r := 2) _ U
  push_cast
  linarith

end
end EAS.HomogeneousEmbedding

#print axioms EAS.HomogeneousEmbedding.velocity_regular_representative
#print axioms EAS.HomogeneousEmbedding.article_velocity_C2
