import EASD.IntervalBound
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

open EAS.DMirror
open scoped BoundedContinuousFunction
variable {d : ℕ} {σ : ℝ} {Z : StateSpace (d+1) (k+1)}
    (hk : ((d+1 : ℕ) : ℝ) < 2 * k) (hs : 0 < σ) (hd : σ < (d+1 : ℕ))
    (c : EulerPath σ Z T)

include hk hs hd
theorem finite_breakdown_of_compact (H : CompactBound) (hp : NonnegativeData Z)
    (hi : BreakdownData σ (lifeRho σ Z 0) (lifeVel σ Z 0)) :
    ∃ L : ℝ, 0 < L ∧ IsLUB (lifetimes σ Z) L ∧ live σ Z = Ico 0 L ∧
      L ≤ 1 / (-compressionAt σ (lifeRho σ Z 0) (lifeVel σ Z 0)) ∧
      (∫⁻ s in Ico (0:ℝ) L, eLpNorm (fderiv ℝ (lifeVel σ Z s)) ∞ volume) = ⊤ ∧
      (∀ s ∈ Ico (0:ℝ) L, ∀ x, ‖lifeVel σ Z s x‖ ≤ ‖Z.2.val.1‖) ∧
      (⨆ s ∈ Ico (0:ℝ) L, eLpNorm (lifeVel σ Z s) ∞ volume) ≤ ENNReal.ofReal ‖Z.2.val.1‖ := by
  let A := 1 / (-compressionAt σ (lifeRho σ Z 0) (lifeVel σ Z 0))
  have hb : A ∈ upperBounds (lifetimes σ Z) := by
    rintro U ⟨b⟩
    exact (b.bound_of_compact hk hs hd H hp hi).le
  have hn := lifetimes_nonempty hk hs hd hp
  have hL := isLUB_csSup hn (show BddAbove (lifetimes σ Z) from ⟨A,hb⟩)
  let L := sSup (lifetimes σ Z)
  obtain ⟨U,hu⟩ := hn
  have ha := hL.1 hu
  obtain ⟨b⟩ := hu
  have hv (s) (j : s ∈ Ico (0:ℝ) L) : ∀ x, ‖lifeVel σ Z s x‖ ≤ ‖Z.2.val.1‖ := by
    obtain ⟨S,hs',⟨a⟩⟩ := below_lifetime hL j.2
    have hj : s ∈ Icc (0:ℝ) S := ⟨j.1,hs'.le⟩
    rw [(life_fields_eq hk hs hd a hj).2]
    exact (a.basic_bounds hk hs hd hp s hj).2
  refine ⟨L,b.positive.trans_le ha,hL,live_eq hk hs hd hp hL,hL.2 hb,
    maximal_continuation hk hs hd hp hL,hv,?_⟩
  refine iSup_le fun s => iSup_le fun j => ?_
  have h := (maximal_representatives hk hs hd
    (show s ∈ live σ Z by rw [live_eq hk hs hd hp hL]; exact j)).2.2.2
  rw [eLpNorm_exponent_top h.continuous.aestronglyMeasurable]
  exact eLpNormEssSup_le_of_ae_bound (Eventually.of_forall (hv s j))

end
end EAS.Mild
#print axioms EAS.Mild.finite_breakdown_of_compact

