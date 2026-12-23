import EASD.HeatDivContinuity
import EASD.HeatDifference
open SobolevSpace.Approximation Filter
open PDE HeatEquation.WholeSpace
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace EAS.MixedSobolev EAS.DataApproximation
open EAS.HomogeneousEmbedding EAS.HomogeneousInterpolation EAS.UniformTime
local notation "Pt" => EAS.MixedSobolev.Point
open scoped ENNReal Sobolev Topology
namespace EAS.Mild
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 650000
variable {n k m : ℕ} {t : ℝ}

open scoped NNReal

theorem continuous_family {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (A : PosTime → X →L[ℝ] Y)
    (hb : ∃ C : ℝ, 0 ≤ C ∧ ∀ {t : ℝ} (ht : 0 < t), ‖A ⟨t,ht⟩‖ ≤ C)
    (hc : ∀ x, Continuous (fun t => A t x)) :
    Continuous (fun z : PosTime × X => A z.1 z.2) := by
  obtain ⟨C,hC,h⟩ := hb
  exact continuous_prod_of_dense_continuous_lipschitzWith' _ ⟨C,hC⟩ dense_univ
    (fun t => (A t).lipschitzWith_of_opNorm_le (h t.property)) (fun x _ => hc x)

theorem bilinear_continuous {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (B : X →L[ℝ] Y →L[ℝ] Z) :
    Continuous (fun z : X × Y => B z.1 z.2) :=
  (B.continuous.comp continuous_fst).clm_apply continuous_snd

variable [NeZero n] (hk : (n : ℝ) < 2 * k)
include hk in
theorem velocityHeat_continuous :
    Continuous (fun z : PosTime × VField n k => velocityHeat n k z.1.property z.2) := by
  apply continuous_family (fun t => velocityHeat n k t.property) (velocityHeat_norm n k)
  intro x
  have hh : (fun t : PosTime => velocityHeat n k t.property x) =
      fun t : PosTime => freeVelocity x t.val := by
    funext t
    rw [freeVelocity, dite_eq_left (show 0 < t.val from t.property)]
  rw [hh]
  exact (freeVelocity_continuous hk x).comp continuous_subtype_val

theorem alignmentHeat_continuous (hk0 : 0 < k) {σ : ℝ} (hs : 0 < σ) (hd : σ < n) :
    Continuous (fun z : PosTime × DensitySpace n k × VField n k =>
      alignmentHeat hk0 hk hs hd z.1.property z.2.1 z.2.2) := by
  have hc := @bilinear_continuous (DensitySpace n k) (VField n k) (VField n k)
    _ (Submodule.normedSpace (densityGraph n k)) _ _ _ _ (forceCLM hk0 hk hs hd)
  have he := (velocityHeat_continuous hk).comp
    ((continuous_fst (X := PosTime)).prodMk (hc.comp continuous_snd))
  exact he

theorem densityDivHeat_continuous :
    Continuous (fun z : PosTime × DensitySpace n k × VField n k =>
      densityDivHeat hk z.1.property z.2.1 z.2.2) := by
  have ha := @bilinear_continuous (DensitySpace n k) (VField n k) (W^{k,2}(ℝ^n; Pt n))
    _ (Submodule.normedSpace (densityGraph n k)) _ _ _ _ (densityFluxHmCLM hk (Nat.le_succ k))
  have hb := @bilinear_continuous (DensitySpace n k) (VField n k) (W^{1,1}(ℝ^n; Pt n))
    _ (Submodule.normedSpace (densityGraph n k)) _ _ _ _ (densityFluxCLM (velocityExponent hk))
  have h1 := (sobolevDiv_continuous (n := n) (p := 2) (by norm_num) k).comp
    (continuous_fst.prodMk (ha.comp continuous_snd))
  have h2 := (sobolevDiv_continuous (n := n) (p := 1) (by norm_num) 1).comp
    (continuous_fst.prodMk (hb.comp continuous_snd))
  apply continuous_induced_rng.mpr
  exact h1.prodMk h2

end
end EAS.Mild
#print axioms EAS.Mild.continuous_family
#print axioms EAS.Mild.bilinear_continuous
#print axioms EAS.Mild.velocityHeat_continuous
#print axioms EAS.Mild.alignmentHeat_continuous
#print axioms EAS.Mild.densityDivHeat_continuous