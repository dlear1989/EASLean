import EASD.QuantitativeFrequencySplit
import EASD.FourierLowPassScaling
import PDE.Analysis.Integration.ConvolutionL2
open MeasureTheory FourierTransform SobolevSpace SobolevSpace.GraphSpace EAS.MixedSobolev
open EAS.HomogeneousInterpolation
open scoped ENNReal SchwartzMap Convolution Sobolev
namespace EAS.HomogeneousEmbedding
noncomputable section
set_option maxHeartbeats 900000
variable {n k : ℕ}

theorem low_graph_L2 (K : 𝓢(Point n, ℝ)) (u : Lp ℝ ∞ (volume : Measure (Point n)))
    (hu : MemLp (u : Point n → ℝ) 2 volume) :
    ∃ L : W^{k,2}(ℝ^n), baseRepresentative L =ᵐ[volume]
      (K ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] u) := by
  let f := K ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] u
  have hw := PDE.integrable_polynomialWeight_smul_of_memLp le_top (Lp.memLp u)
  have hc : ContDiff ℝ k f :=
    (SchwartzMap.contDiff_convolution (ContinuousLinearMap.mul ℝ ℝ) K hw).of_le (by simp)
  have hmem (a : DerivIndex n k) :
      MemLp (PDE.iteratedPartialDeriv a.toList f) 2 (domainMeasure n Set.univ) := by
    let D : 𝓢(Point n, ℝ) := LineDeriv.iteratedLineDerivOp
      (fun j : Fin a.toList.length => EuclideanSpace.single (a.toList.get j) (1 : ℝ)) K
    have hD : (D : Point n → ℝ) = PDE.iteratedPartialDeriv a.toList K :=
      SchwartzMap.coe_iteratedLineDerivOp a.toList K
    unfold f
    rw [iteratedPartial_convolution_bounded,← hD,domainMeasure,Measure.restrict_univ]
    exact PDE.Analysis.memLp_convolution_two D.integrable hu
  obtain ⟨L,hL⟩ := exists_of_contDiffOn_memLp isOpen_univ hc.contDiffOn hmem
  refine ⟨L,?_⟩
  change (L.val (baseIndex n k) : Point n → ℝ) =ᵐ[volume] f
  simpa only [baseIndex_toList,PDE.iteratedPartialDeriv,domainMeasure,Measure.restrict_univ]
    using hL (baseIndex n k)

theorem integer_graph_of_base [NeZero n] (U : VelocitySpace n k ℝ)
    (hu : MemLp (U.val.1 : Point n → ℝ) 2 volume) :
    ∃ W : W^{k,2}(ℝ^n), baseRepresentative W =ᵐ[volume] U.val.1 := by
  obtain ⟨_,_,h⟩ := real_frequency_graph_split_norm (n:=n) (k:=k) (m:=k)
  obtain ⟨L,H,he,hl,_⟩ := h U
  rw [real_schwartz_convolution] at hl
  obtain ⟨Q,hQ⟩ := low_graph_L2 (k:=k)
    ((𝓕⁻ cutoffSchwartz : 𝓢(Point n, ℂ)).postcompCLM Complex.reCLM) U.val.1 hu
  refine ⟨Q+H,?_⟩
  have ha := baseRepresentative_add_ae Q H
  simp only [domainMeasure,Measure.restrict_univ] at ha
  filter_upwards [ha,he,hl,hQ] with x hx hy hz hw
  rw [hx,hy,hz,hw]
end
end EAS.HomogeneousEmbedding
#print axioms EAS.HomogeneousEmbedding.integer_graph_of_base
