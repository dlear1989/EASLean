import EASD.ExactTime
open SobolevSpace.Approximation Filter
open PDE
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace EAS.MixedSobolev EAS.DataApproximation
open EAS.HomogeneousEmbedding EAS.HomogeneousInterpolation
local notation "Pt" => EAS.MixedSobolev.Point
open scoped Gradient Laplacian ENNReal Sobolev Topology
namespace EAS.UniformTime
noncomputable section
variable {n k m : ℕ}

def massClass (R : DensitySpace n m) : Mass n :=
  wholeSpaceRowCLM 1 (R.val.2.val (baseIndex n 1))

def gradientClass (R : DensitySpace n m) : Grad n :=
  ∑ j : Fin n, (injectAxis j).compLp
    (wholeSpaceRowCLM 1 (R.val.2.val (singleDerivIndex n j)))

theorem massClass_ae (R : DensitySpace n m) :
    (massClass R : Pt n → ℝ) =ᵐ[volume] R.val.2.val (baseIndex n 1) :=
  wholeSpaceRowCLM_ae 1 _

theorem gradientClass_ae (R : DensitySpace n m) (i : Fin n) :
    (fun x => gradientClass R x i) =ᵐ[volume] R.val.2.val (singleDerivIndex n i) := by
  let c := fun j => wholeSpaceRowCLM 1 (R.val.2.val (singleDerivIndex n j))
  have he : ∀ᵐ x ∂volume, ∀ j, (injectAxis j).compLp (c j) x =
      injectAxis j (R.val.2.val (singleDerivIndex n j) x) := by
    apply ae_all_iff.mpr
    intro j
    filter_upwards [(injectAxis j).coeFn_compLp (c j),
      wholeSpaceRowCLM_ae 1 (R.val.2.val (singleDerivIndex n j))] with x hx hy
    exact hx.trans (congrArg (injectAxis j) hy)
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun j => (injectAxis j).compLp (c j)),he]
    with x hx hh
  unfold gradientClass
  rw [hx,Finset.sum_apply]
  simp_rw [hh]
  simp [injectAxis,Pi.single_apply]

theorem massClass_mollify (μ : Mollifier n) {ε : ℝ} (hε : 0 < ε) (R : DensitySpace n m) :
    (massClass (mollifyDensity μ hε R) : Pt n → ℝ) =ᵐ[volume]
      mollifyVector μ ε (massClass R) := by
  have hh := VectorValued.mollify_apply_ae μ hε (by norm_num) R.val.2 (baseIndex n 1)
  have he := convolution_congr (f := scaled μ ε) (ContinuousLinearMap.lsmul ℝ ℝ)
    EventuallyEq.rfl (massClass_ae R).symm
  exact (massClass_ae _).trans (hh.trans (EventuallyEq.of_eq he))

theorem gradientClass_mollify (μ : Mollifier n) {ε : ℝ} (hε : 0 < ε) (R : DensitySpace n m) :
    (gradientClass (mollifyDensity μ hε R) : Pt n → Pt n) =ᵐ[volume]
      mollifyVector μ ε (gradientClass R) := by
  have hh (j : Fin n) : ∀ᵐ x ∂volume,
      gradientClass (mollifyDensity μ hε R) x j = mollifyVector μ ε (gradientClass R) x j := by
    let L : Pt n →L[ℝ] ℝ := EuclideanSpace.proj j
    have hc := VectorValued.mollify_apply_ae μ hε (by norm_num) R.val.2 (singleDerivIndex n j)
    have he := convolution_congr (f := scaled μ ε) (ContinuousLinearMap.lsmul ℝ ℝ)
      EventuallyEq.rfl (gradientClass_ae R j).symm
    have hm := mollifyVector_map μ hε L ((Lp.memLp (gradientClass R)).locallyIntegrable le_rfl)
    filter_upwards [gradientClass_ae (mollifyDensity μ hε R) j,hc] with x hx hy
    exact hx.trans (hy.trans ((congrFun he x).trans (congrFun hm.symm x)))
  filter_upwards [ae_all_iff.mpr hh] with x hx
  exact PiLp.ext hx

end
end EAS.UniformTime
#print axioms EAS.UniformTime.massClass_ae
#print axioms EAS.UniformTime.gradientClass_ae
#print axioms EAS.UniformTime.massClass_mollify
#print axioms EAS.UniformTime.gradientClass_mollify