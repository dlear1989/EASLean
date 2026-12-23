import EASD.CommonRate
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace EAS.MixedSobolev EAS.DataApproximation
open EAS.HomogeneousEmbedding EAS.HomogeneousInterpolation
local notation "Pt" => EAS.MixedSobolev.Point
open scoped ENNReal Sobolev Topology
namespace EAS.UniformTime
noncomputable section
variable {n k : ℕ} [NeZero n]
variable (hk : (n : ℝ) < 2 * k)

theorem common_comparison {P Q H : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hH : 0 ≤ H) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (U : ℝ → Flow n k) (S : ℝ → W^{k+1,2}(ℝ^n)) (r : ℝ → Mass n) (g : ℝ → Grad n) (T : ℝ),
      ContinuousOn U (Icc 0 T) → ContinuousOn S (Icc 0 T) →
      ContinuousOn r (Icc 0 T) → ContinuousOn g (Icc 0 T) →
      (∀ t ∈ Icc 0 T, ‖r t‖ ≤ ‖r 0‖) →
      (∀ t ∈ Icc 0 T, ‖(U t).val.1‖ ≤ ‖(U 0).val.1‖) →
      (∀ t ∈ Icc 0 T, Real.sqrt (densityJetEnergy (S t)) ≤
        Real.sqrt (densityJetEnergy (S 0)) +
          ∫ s in (0:ℝ)..t, P * densityNormRate hk (U s) (S s)) →
      (∀ t ∈ Icc 0 T, topWordEnergy (U t) ≤ topWordEnergy (U 0) +
          ∫ s in (0:ℝ)..t, Q * manuscriptVelocityRate
            (by push_cast; linarith : (n : ℝ) < 2 * (k+1 : ℕ)) (U s) (S s) (r s)) →
      (∀ t ∈ Icc 0 T, ‖g t‖ ≤ ‖g 0‖ + ∫ s in Icc (0:ℝ) t, gradientRate H (U s) (r s) (g s)) →
      ∀ A : ℝ, size (U 0) (S 0) (r 0) (g 0) ≤ A →
      ∀ t ∈ Icc 0 T, t ≤ 1 / (2*C*A) → size (U t) (S t) (r t) (g t) ≤ 2*A := by
  obtain ⟨C,hC,hjoint⟩ := joint_quadratic hk hP hQ hH
  refine ⟨C,hC,fun U S r g T hu hs hr hg hm hv hd he hw A ha t ht htt => ?_⟩
  let X := fun s => size (U s) (S s) (r s) (g s)
  have hx := size_continuous hu hs hr hg
  have hpos (s : ℝ) : 0 < X s := zero_lt_one.trans_le (size_bounds _ _ _ _).1
  have hA := (hpos 0).trans_le ha
  have hsmall : 2*C*A*t ≤ 1 := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp htt
  apply quadratic_time (X := X) hC.le hA hx (fun s _ => (hpos s).le) _ ht hsmall
  intro b hb
  have hm' : (n : ℝ) < 2 * (k+1 : ℕ) := by push_cast; linarith
  have sub : Icc 0 b ⊆ Icc 0 T := Icc_subset_Icc_right hb.2
  have h1 : IntervalIntegrable (fun s => P * densityNormRate hk (U s) (S s)) volume 0 b :=
    ((continuousOn_const.mul (densityNormRate_continuousOn hk hu hs)).mono sub).intervalIntegrable_of_Icc hb.1
  have h2 : IntervalIntegrable (fun s => Q * manuscriptVelocityRate hm' (U s) (S s) (r s)) volume 0 b :=
    ((continuousOn_const.mul (manuscriptVelocityRate_continuous hm' hu hs hr)).mono sub).intervalIntegrable_of_Icc hb.1
  have hvb : ContinuousOn (fun s => ‖(U s).val.1‖) (Icc 0 T) :=
    ((continuous_fst.comp continuous_subtype_val).comp_continuousOn hu).norm
  have h3 : IntervalIntegrable (fun s => gradientRate H (U s) (r s) (g s)) volume 0 b := by
    have hc := hvb.add (topWordEnergy_continuous.comp_continuousOn hu)
    have hcont : ContinuousOn (fun s => gradientRate H (U s) (r s) (g s)) (Icc 0 T) :=
      ((continuousOn_const.mul (continuousOn_const.mul hc)).mul hg.norm).add
        ((continuousOn_const.mul (continuousOn_const.mul hc)).mul hr.norm)
    exact (hcont.mono sub).intervalIntegrable_of_Icc hb.1
  have h4 : IntervalIntegrable (fun s => C * X s ^ 2) volume 0 b :=
    ((continuousOn_const.mul (hx.pow 2)).mono sub).intervalIntegrable_of_Icc hb.1
  have hi : (∫ s in (0:ℝ)..b, jointRate hk P Q H (U s) (S s) (r s) (g s)) ≤
      ∫ s in (0:ℝ)..b, C * X s ^ 2 :=
    intervalIntegral.integral_mono_on hb.1 ((h1.add h2).add h3) h4 (fun s _ => hjoint _ _ _ _)
  unfold jointRate at hi
  rw [intervalIntegral.integral_add (h1.add h2) h3, intervalIntegral.integral_add h1 h2,
    intervalIntegral.integral_const_mul C] at hi
  have hw' := hw b hb
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hb.1] at hw'
  change X 0 ≤ A at ha
  change X b ≤ _
  unfold X at hi ha ⊢
  unfold size at hi ha ⊢
  linarith only [hm b hb,hv b hb,hd b hb,he b hb,hw',ha,hi]

end
end EAS.UniformTime
#print axioms EAS.UniformTime.common_comparison
