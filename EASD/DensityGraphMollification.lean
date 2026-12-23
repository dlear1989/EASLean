import EASD.DensitySpace
import EASD.UniformMollification

open MeasureTheory TopologicalSpace Set Filter SobolevSpace.GraphSpace
open SobolevSpace.Approximation
open scoped ENNReal Sobolev Topology Convolution

namespace EAS.MixedSobolev
noncomputable section

/-- Convolving both components by the same kernel preserves compatibility. -/
theorem density_mollify_compatible {n m : ℕ} (μ : Mollifier n)
    {ε : ℝ} (hε : 0 < ε) (U : DensitySpace n m) :
    (SobolevSpace.VectorValued.mollifyCLM μ hε (by norm_num) U.val.1,
      SobolevSpace.VectorValued.mollifyCLM μ hε (by norm_num) U.val.2) ∈ densityGraph n m := by
  apply (mem_densityGraph_iff_ae _).mpr
  have hU := (mem_densityGraph_iff_ae U.val).mp U.property
  change (U.val.1.val (baseIndex n m) : Point n → ℝ) =ᵐ[
    SobolevSpace.domainMeasure n (⊤ : Opens (Point n))]
      (U.val.2.val (baseIndex n 1) : Point n → ℝ) at hU
  have hUV : (U.val.1.val (baseIndex n m) : Point n → ℝ) =ᵐ[volume]
      (U.val.2.val (baseIndex n 1) : Point n → ℝ) := by
    simpa only [SobolevSpace.domainMeasure, Opens.coe_top, Measure.restrict_univ] using hU
  have heq := convolution_congr (f := scaled μ ε) (ContinuousLinearMap.lsmul ℝ ℝ)
    EventuallyEq.rfl hUV
  have hH := SobolevSpace.VectorValued.mollify_apply_ae μ hε (by norm_num)
    U.val.1 (baseIndex n m)
  have hW := SobolevSpace.VectorValued.mollify_apply_ae μ hε (by norm_num)
    U.val.2 (baseIndex n 1)
  simp only [SobolevSpace.domainMeasure, Opens.coe_top, Measure.restrict_univ]
  change _ =ᵐ[volume] _
  filter_upwards [hH, hW] with x hxH hxW
  exact hxH.trans ((congrFun heq x).trans hxW.symm)

/-- Mollification in the complete compatible density intersection. -/
def mollifyDensity {n m : ℕ} (μ : Mollifier n) {ε : ℝ} (hε : 0 < ε)
    (U : DensitySpace n m) : DensitySpace n m :=
  ⟨(SobolevSpace.VectorValued.mollifyCLM μ hε (by norm_num) U.val.1,
    SobolevSpace.VectorValued.mollifyCLM μ hε (by norm_num) U.val.2),
    density_mollify_compatible μ hε U⟩

/-- Neither of the two Sobolev norms increases under this common mollification. -/
theorem norm_mollifyDensity_le {n m : ℕ} (μ : Mollifier n) {ε : ℝ} (hε : 0 < ε)
    (U : DensitySpace n m) : ‖mollifyDensity μ hε U‖ ≤ ‖U‖ := by
  change max ‖SobolevSpace.VectorValued.mollifyCLM μ hε (by norm_num) U.val.1‖
    ‖SobolevSpace.VectorValued.mollifyCLM μ hε (by norm_num) U.val.2‖ ≤
      max ‖U.val.1‖ ‖U.val.2‖
  exact max_le_max
    (SobolevSpace.VectorValued.norm_mollify_le μ hε (by norm_num) U.val.1)
    (SobolevSpace.VectorValued.norm_mollify_le μ hε (by norm_num) U.val.2)

/-- Actual convergence in the complete Hm ∩ W11 graph norm. -/
theorem mollifyDensity_tendsto {n m : ℕ} (μ : Mollifier n) (U : DensitySpace n m)
    (ε : ℕ → ℝ) (hε : ∀ i, 0 < ε i) (hε0 : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun i => mollifyDensity μ (hε i) U) atTop (𝓝 U) := by
  apply tendsto_subtype_rng.mpr
  exact (SobolevSpace.VectorValued.tendsto_mollifyCLM μ (by norm_num) U.val.1 ε hε hε0).prodMk_nhds
    (SobolevSpace.VectorValued.tendsto_mollifyCLM μ (by norm_num) U.val.2 ε hε hε0)

end
end EAS.MixedSobolev

#print axioms EAS.MixedSobolev.density_mollify_compatible
#print axioms EAS.MixedSobolev.norm_mollifyDensity_le
#print axioms EAS.MixedSobolev.mollifyDensity_tendsto
