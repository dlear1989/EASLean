import EASD.HeatCouplingTime
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace EAS.Mild
noncomputable section
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def buildKernel (D : PosTime → X →L[ℝ] Y →L[ℝ] X)
    (A : PosTime → X →L[ℝ] Y →L[ℝ] Y) (V : TransportFamily Y) {ε d a : ℝ} (hε : 0 < ε)
    (hc : Continuous (fun z : PosTime × X × Y => D z.1 z.2.1 z.2.2))
    (hf : Continuous (fun z : PosTime × X × Y => A z.1 z.2.1 z.2.2))
    (hd : 0 ≤ d) (ha : 0 ≤ a)
    (hD : ∀ t : PosTime, ∀ x y, ‖D t x y‖ ≤ d * t.val ^ (-(1/2 : ℝ)) * ‖x‖ * ‖y‖)
    (hA : ∀ t : PosTime, ∀ x y, ‖A t x y‖ ≤ a * ‖x‖ * ‖y‖) :
    Kernel (X × Y) ε (d+a+V.C) where
  op := scaledCoupling D A V ε
  continuous := scaledCoupling_continuous D A V hε hc hf
  bound := scaledCoupling_bound D A V hε hd ha hD hA
  viscosity := hε
  coefficient := add_nonneg (add_nonneg hd ha) V.nonneg

open EAS.MixedSobolev EAS.HomogeneousEmbedding
variable {n k : ℕ} [NeZero n] {σ ε : ℝ}
    (hk0 : 0 < k) (hk : (n : ℝ) < 2 * k) (hs : 0 < σ) (hd : σ < n)
    (V : TransportFamily (VField n k)) (hε : 0 < ε)

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 850000

def mixedKernel (hk0 : 0 < k) (hk : (n : ℝ) < 2 * k) (hs : 0 < σ) (hd : σ < n)
    (V : TransportFamily (VField n k)) (hε : 0 < ε) :
    Kernel (StateSpace n k) ε
      ((densityDivHeat_bound hk).choose + (alignmentHeat_bound hk0 hk hs hd).choose + V.C) :=
  @buildKernel (DensitySpace n k) (VField n k)
    _ (Submodule.normedSpace (densityGraph n k)) _ _
    (fun t => densityDivHeat hk t.property)
    (fun t => alignmentHeat hk0 hk hs hd t.property) V ε _ _ hε
    (densityDivHeat_continuous hk) (alignmentHeat_continuous hk hk0 hs hd)
    (densityDivHeat_bound hk).choose_spec.1 (alignmentHeat_bound hk0 hk hs hd).choose_spec.1
    (fun t => (densityDivHeat_bound hk).choose_spec.2 t.property)
    (fun t => (alignmentHeat_bound hk0 hk hs hd).choose_spec.2 t.property)

theorem mixedKernel_apply {r : ℝ} (hr : 0 < r) (z w : StateSpace n k) :
    (mixedKernel hk0 hk hs hd V hε).op r z w =
      (-densityDivHeat hk (mul_pos hε hr) z.1 w.2,
        alignmentHeat hk0 hk hs hd (mul_pos hε hr) z.1 w.2 -
          V.op ⟨ε*r,mul_pos hε hr⟩ z.2 w.2) :=
  @scaledCoupling_apply (DensitySpace n k) (VField n k)
    _ (Submodule.normedSpace (densityGraph n k)) _ _
    (fun t => densityDivHeat hk t.property)
    (fun t => alignmentHeat hk0 hk hs hd t.property) V ε r (mul_pos hε hr) z w

theorem mixed_solution {M : ℝ} (hM : 0 ≤ M) :
    ∃ T : ℝ, ∃ ht : 0 < T, ∀ Z : StateSpace n k, ‖Z‖ ≤ M →
      ∃! u : Path (StateSpace n k) T, ‖u‖ ≤ 2*M ∧
        (mixedKernel hk0 hk hs hd V hε).Solves ht.le (freePath hk ε T Z) u ∧
        u ⟨0,le_rfl,ht.le⟩ = Z :=
  solution_with_freePath hk (mixedKernel hk0 hk hs hd V hε) hM

end
end EAS.Mild
#print axioms EAS.Mild.buildKernel
#print axioms EAS.Mild.mixedKernel
#print axioms EAS.Mild.mixedKernel_apply
#print axioms EAS.Mild.mixed_solution