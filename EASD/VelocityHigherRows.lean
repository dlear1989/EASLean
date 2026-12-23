import PDE.DistributionTheory.TemperedDistribution.Sobolev
import EASD.PhysicalVelocityIntegral
import PDE.Spaces.Sobolev.Fractional.Integer.RealPart
open MeasureTheory EAS.MixedSobolev SobolevSpace SobolevSpace.GraphSpace SobolevSpace.Fractional
open scoped ENNReal Sobolev SchwartzMap Distributions LineDeriv Laplacian
namespace EAS.HomogeneousEmbedding
noncomputable section
variable {n k : ℕ}

theorem scalar_word_laplacian (U : VelocitySpace n k ℝ) (H : VelocitySpace n (k+2) ℝ)
    (he : U.val.1 = H.val.1) (a : Fin k → Fin n) :
    ∃ f : Lp ℂ 2 (volume : Measure (Point n)),
      Δ (Complex.ofRealCLM.compLp (U.val.2 a) : 𝓢'(Point n, ℂ)) = (f : 𝓢'(Point n, ℂ)) := by
  let d := fun i : Fin n => Complex.ofRealCLM.compLp (H.val.2 (Fin.cons i (Fin.cons i a)))
  refine ⟨∑ i, d i,?_⟩
  rw [TemperedDistribution.laplacian_eq_sum (EuclideanSpace.basisFun (Fin n) ℝ)]
  simp only [EuclideanSpace.basisFun_apply]
  change _ = Lp.toTemperedDistributionCLM ℂ volume 2 (∑ i, d i)
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hw := (mem_graph_iff_weak _).mp U.property a
  have hh := (mem_graph_iff_weak _).mp H.property (Fin.cons i (Fin.cons i a))
  rw [List.ofFn_cons, List.ofFn_cons] at hh
  have h := tempered_derivative_of_weak _ _ _
    (mapped_weak_derivative Complex.ofRealCLM _ _ _ hw)
  have h' := tempered_derivative_of_weak _ _ _
    (mapped_weak_derivative Complex.ofRealCLM _ _ _ hh)
  rw [← h, he]
  exact h'

theorem scalar_word_H2 (U : VelocitySpace n k ℝ) (H : VelocitySpace n (k+2) ℝ)
    (he : U.val.1 = H.val.1) (a : Fin k → Fin n) :
    ∃ W : W^{2,2}(ℝ^n), wholeSpaceL2Equiv.symm (U.val.2 a) =
      wkpBaseCoordinateCLM (lowerOrderCLM (by norm_num : 1 ≤ 2) W) := by
  let u := Complex.ofRealCLM.compLp (U.val.2 a)
  obtain ⟨f,hf⟩ := scalar_word_laplacian U H he a
  have h0 : TemperedDistribution.MemSobolev 0 2 (u : 𝓢'(Point n, ℂ)) :=
    TemperedDistribution.memSobolev_zero_iff.mpr ⟨u,rfl⟩
  have hd : TemperedDistribution.MemSobolev 0 2 (Δ (u : 𝓢'(Point n, ℂ))) :=
    TemperedDistribution.memSobolev_zero_iff.mpr ⟨f,hf⟩
  have ht : TemperedDistribution.MemSobolev 2 2 (u : 𝓢'(Point n, ℂ)) := by
    simpa only [zero_add] using h0.add_two_of_laplacian hd
  obtain ⟨W,hW⟩ := exists_wkpSpaceOn_two_re_of_memSobolev u ht
  refine ⟨W,wholeSpaceL2Equiv.injective ?_⟩
  rw [LinearIsometryEquiv.apply_symm_apply]
  apply Lp.ext
  apply Filter.EventuallyEq.trans _ (wholeSpaceL2Equiv_ae _).symm
  change _ =ᵐ[volume] (W.val (baseIndex n 2) : Point n → ℝ)
  filter_upwards [hW,Complex.ofRealCLM.coeFn_compLp (U.val.2 a)] with x hx hy
  exact (congrArg Complex.re hy).symm.trans hx.symm

end
end EAS.HomogeneousEmbedding
#print axioms EAS.HomogeneousEmbedding.scalar_word_laplacian
#print axioms EAS.HomogeneousEmbedding.scalar_word_H2
