import EASD.ViscousWeakBounds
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

attribute [local instance] stateNormed
local instance (n k : ℕ) (T : ℝ) : NormedSpace ℝ (Path (StateSpace n k) T) :=
  @pathNormed (StateSpace n k) _ (stateNormed n k) T
variable {T ε : ℝ} (hT : 0 ≤ T) 
variable {u : Path (StateSpace n k) T}
variable {Z W : StateSpace n k}

theorem local_test_pair {u : ℕ → HeatLp n ∞ (Pt n)} {v : HeatLp n ∞ (Pt n)}
    (f : ℕ → Pt n → Pt n) (g : Pt n → Pt n) (hf : ∀ j, Continuous (f j)) (hg : Continuous g)
    (hu : ∀ j, ⇑(u j) =ᵐ[volume] f j) (hv : ⇑v =ᵐ[volume] g)
    (hc : ∀ K, IsCompact K → TendstoUniformlyOn f g atTop K) (φ : Test n) :
    Tendsto (fun j => testPairing ∞ φ (u j)) atTop (𝓝 (testPairing ∞ φ v)) := by
  have he (w : HeatLp n ∞ (Pt n)) (b : Pt n → Pt n) (h : ⇑w =ᵐ[volume] b) :
      testPairing ∞ φ w = ∫ x, φ x • b x := by
    rw [testPairing_apply]
    exact integral_congr_ae (h.mono fun x hx => congrArg (φ x • ·) hx)
  have hi (b : Pt n → Pt n) (hb : Continuous b) : Integrable (fun x => φ x • b x) :=
    (φ.contDiff.continuous.smul hb).integrable_of_hasCompactSupport
      (φ.hasCompactSupport.smul_right)
  apply Metric.tendsto_nhds.mpr
  intro e he'
  let A := ∫ x, ‖φ x‖
  have ha : 0 ≤ A := integral_nonneg fun _ => norm_nonneg _
  let d := e/(A+1)
  have hd : 0 < d := by unfold d; positivity
  have hl : A*d < e := by
    have hh : (A+1)*d = e := mul_div_cancel₀ _ (by positivity)
    linarith
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp
    (hc _ φ.hasCompactSupport) d hd] with j hj
  rw [dist_comm,dist_eq_norm,he _ _ hv,he _ _ (hu j),← integral_sub (hi _ hg) (hi _ (hf j))]
  apply lt_of_le_of_lt _ hl
  have hh := (φ.contDiff.continuous.integrable_of_hasCompactSupport
    (μ:=volume) φ.hasCompactSupport).norm.mul_const d
  refine (norm_integral_le_of_norm_le hh ?_).trans_eq (integral_mul_const _ _)
  refine Eventually.of_forall fun x => ?_
  rw [← smul_sub,norm_smul]
  by_cases hx : x ∈ tsupport φ
  · exact mul_le_mul_of_nonneg_left ((dist_eq_norm _ _).symm.le.trans (hj x hx).le) (norm_nonneg _)
  simp [image_eq_zero_of_notMem_tsupport hx]

end
end EAS.Mild
#print axioms EAS.Mild.local_test_pair

