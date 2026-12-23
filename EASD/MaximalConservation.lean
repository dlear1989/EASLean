import EASD.MaximalFormula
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

include hk hs hd
theorem maximal_conservation (hp : NonnegativeData Z) (j : t ∈ live σ Z) :
    (∀ x, 0 ≤ lifeRho σ Z t x) ∧
    Integrable (lifeRho σ Z t) ∧
    (∫ x, lifeRho σ Z t x) = ∫ x, lifeRho σ Z 0 x ∧
    Integrable (fun x => lifeRho σ Z t x • lifeVel σ Z t x) ∧
    (∫ x, lifeRho σ Z t x • lifeVel σ Z t x) =
      ∫ x, lifeRho σ Z 0 x • lifeVel σ Z 0 x := by
  obtain ⟨U,⟨b⟩,a⟩ := j
  have j0 := left_mem_Icc.mpr b.positive.le
  obtain ⟨hr,hv⟩ := life_fields_eq hk hs hd b a
  obtain ⟨hr0,hv0⟩ := life_fields_eq hk hs hd b j0
  rw [hr,hv,hr0,hv0]
  exact ⟨b.positive_data hk hs hd hp t a,
    (density_L1_representative _ _ (b.density ⟨t,a⟩)).1,
    (b.basic_bounds hk hs hd hp t a).1.trans (b.basic_bounds hk hs hd hp 0 j0).1.symm,
    b.momentum_int a,b.momentum hk hs hd hp a⟩

theorem maximal_moment (hp : NonnegativeData Z)
    (hi : Integrable (fun x => lifeRho σ Z 0 x * ‖x‖)) (j : t ∈ live σ Z) :
    Integrable (fun x => lifeRho σ Z t x * ‖x‖) ∧
      (∫ x, lifeRho σ Z t x * ‖x‖) ≤
        (∫ x, lifeRho σ Z 0 x * ‖x‖) + t * ‖massClass Z.1‖ * ‖Z.2.val.1‖ := by
  obtain ⟨U,⟨b⟩,a⟩ := j
  have j0 := left_mem_Icc.mpr b.positive.le
  rw [(life_fields_eq hk hs hd b j0).1] at hi ⊢
  rw [(life_fields_eq hk hs hd b a).1,mul_assoc t,mul_comm t]
  exact b.first_moment hk hs hd hp hi a

end
end EAS.Mild
#print axioms EAS.Mild.maximal_conservation
#print axioms EAS.Mild.maximal_moment

