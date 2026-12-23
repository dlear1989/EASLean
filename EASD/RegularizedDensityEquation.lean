import EASD.RegularizedDensityDiffusion
import EASD.RegularizedDensityTransport
import EASD.DensityWeakDifferentiation

open MeasureTheory SobolevSpace SobolevSpace.GraphSpace EAS.MixedSobolev EAS.DataApproximation
open EAS.HomogeneousInterpolation
open scoped ENNReal Sobolev

namespace EAS.HomogeneousEmbedding
noncomputable section

/-- The order-zero tested regularized density equation. Q is the Hm class
of rho div u; its identification and estimate are supplied separately. -/
def RegularizedDensityPDE {n m : ℕ} (A : Fin n → W^{1,∞}(ℝ^n))
    (R V : W^{m+2,2}(ℝ^n)) (Q : W^{m,2}(ℝ^n)) (ε : ℝ) : Prop :=
  ∀ ψ : Test n,
    testPairing 2 ψ (sobolevWordVolumeCLM [] (lowerOrderCLM (by omega : m ≤ m+2) V)) =
      -(∑ j : Fin n, testedProductCLM ∞ 2 2 ψ
        (wholeSpaceRowCLM ∞ ((A j).val (baseIndex n 1)))
        (sobolevWordVolumeCLM [j] (lowerOrderCLM (by omega : m ≤ m+2) R))) +
      ε * testPairing 2 ψ (sobolevWordVolumeCLM [] (regularizedDensityLaplacianCLM R)) -
      testPairing 2 ψ (sobolevWordVolumeCLM [] Q)

/-- The actual L2 commutator for all density rows. -/
def DensityRowCommutator {n m : ℕ} (A : Fin n → W^{1,∞}(ℝ^n))
    (R : W^{m+2,2}(ℝ^n)) (W : JetIndex n m → Lp ℝ 2 (volume : Measure (Point n))) : Prop :=
  ∀ a : JetIndex n m, ∀ φ : Test n, testPairing 2 φ (W a) =
    ∑ j : Fin n, densityTransportClasses
      (wholeSpaceRowCLM ∞ ((A j).val (baseIndex n 1)))
      (wholeSpaceRowCLM ∞ ((A j).val (singleDerivIndex n j)))
      (lowerOrderCLM (by omega : m ≤ m+2) R) (jetWord a) j φ

/-- Whole-space identity pullback agrees with PDEAtlas's isometric equivalence. -/
theorem wholeSpaceRowCLM_eq_equiv {n : ℕ} (u : DerivLp n 2 Set.univ) :
    wholeSpaceRowCLM 2 u = wholeSpaceL2Equiv u := by
  apply Lp.ext
  exact (wholeSpaceRowCLM_ae 2 u).trans (wholeSpaceL2Equiv_ae u).symm

/-- The zero-order PDE implies the differentiated equation of EVERY actual
row. Diffusion and transport compatibility are proved, not additional hypotheses. -/
theorem regularized_density_equation_from_pde {n m : ℕ}
    (A : Fin n → W^{1,∞}(ℝ^n)) (R V : W^{m+2,2}(ℝ^n)) (Q : W^{m,2}(ℝ^n))
    (W : JetIndex n m → Lp ℝ 2 (volume : Measure (Point n))) (ε : ℝ)
    (hpde : RegularizedDensityPDE A R V Q ε) (hcomm : DensityRowCommutator A R W)
    (a : JetIndex n m) :
    regularizedDensityBaseCLM a V =
      -(∑ j : Fin n, (A j).val (baseIndex n 1) •
        (lowerOrderCLM (by norm_num : 1 ≤ 2) (regularizedDensityRowCLM a R)).val (singleDerivIndex n j)) +
        ε • wkpLaplacianCLM (regularizedDensityRowCLM a R) +
        wholeSpaceL2Equiv.symm (densityRowSource W Q a) := by
  have ha : (jetWord a).length ≤ m := by
    simpa only [jetWord, List.length_ofFn] using Nat.le_of_lt_succ a.1.isLt
  have he := density_differentiated_equation_from_pde
    (lowerOrderCLM (by omega : m ≤ m+2) V) (regularizedDensityLaplacianCLM R) Q
    (lowerOrderCLM (by omega : m ≤ m+2) R)
    (fun j => wholeSpaceRowCLM ∞ ((A j).val (baseIndex n 1)))
    (fun j => wholeSpaceRowCLM ∞ ((A j).val (singleDerivIndex n j)))
    (jetWord a) ha ε (W a) (regularizedDensityTransport A R a)
    hpde (hcomm a) (regularizedDensityTransport_test A R a)
  have hv : sobolevWordVolumeCLM (jetWord a) (lowerOrderCLM (by omega : m ≤ m+2) V) =
      wholeSpaceRowCLM 2 (regularizedDensityBaseCLM a V) :=
    (congrArg (wholeSpaceRowCLM 2) (regularizedDensityRow_base a V)).symm
  have hd : sobolevWordVolumeCLM (jetWord a) (regularizedDensityLaplacianCLM R) =
      wholeSpaceRowCLM 2 (wkpLaplacianCLM (regularizedDensityRowCLM a R)) :=
    congrArg (wholeSpaceRowCLM 2) (regularizedDensityRow_laplacian a R)
  rw [hv, hd] at he
  apply wholeSpaceL2Equiv.injective
  simp only [map_add, map_neg, map_smul, LinearIsometryEquiv.apply_symm_apply]
  simp only [regularizedDensityTransport, wholeSpaceRowCLM_eq_equiv] at he
  rw [he]
  simp only [densityRowSource, neg_add_rev]
  abel

/-- The temporal energy estimate now needs the order-zero PDE and its true
commutator, rather than differentiated evolution equations as assumptions. -/
theorem regularized_density_energy_from_pde {n m : ℕ}
    (A : Fin n → W^{1,∞}(ℝ^n)) (R : ℝ → W^{m+2,2}(ℝ^n))
    (V : W^{m+2,2}(ℝ^n)) (Q : W^{m,2}(ℝ^n))
    (W : JetIndex n m → Lp ℝ 2 (volume : Measure (Point n)))
    (t ε : ℝ) (hε : 0 ≤ ε) (hR : HasDerivAt R V t)
    (hpde : RegularizedDensityPDE A (R t) V Q ε)
    (hcomm : DensityRowCommutator A (R t) W) :
    deriv (fun s => ∑ a : JetIndex n m, ‖regularizedDensityBaseCLM a (R s)‖ ^ 2) t ≤
      (∑ j : Fin n, ‖(A j).val (singleDerivIndex n j)‖) *
        (∑ a : JetIndex n m, ‖regularizedDensityBaseCLM a (R t)‖ ^ 2) +
      2 * ∑ a : JetIndex n m, ‖densityRowSource W Q a‖ * ‖regularizedDensityBaseCLM a (R t)‖ := by
  have he := regularized_density_temporal_energy_le A R V
    (fun a => wholeSpaceL2Equiv.symm (densityRowSource W Q a)) t ε hε hR
    (regularized_density_equation_from_pde A (R t) V Q W ε hpde hcomm)
  simpa only [wholeSpaceL2Equiv.symm.norm_map] using he

end
end EAS.HomogeneousEmbedding

#print axioms EAS.HomogeneousEmbedding.wholeSpaceRowCLM_eq_equiv
#print axioms EAS.HomogeneousEmbedding.regularized_density_equation_from_pde
#print axioms EAS.HomogeneousEmbedding.regularized_density_energy_from_pde
