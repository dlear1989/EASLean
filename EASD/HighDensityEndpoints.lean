import EASD.SobolevCommutatorCore

open MeasureTheory SobolevSpace SobolevSpace.GraphSpace EAS.MixedSobolev
open EAS.HomogeneousInterpolation
open scoped ENNReal Sobolev

namespace EAS.HomogeneousEmbedding
noncomputable section

/-- The order-one commutator is exactly a bounded coefficient gradient times
the L2 first density coordinate. -/
def highDensityFirst {n k : ℕ} [NeZero n] (hk : (n : ℝ) < 2 * k)
    (i j : Fin n) (H R : W^{k+1,2}(ℝ^n)) : Lp ℝ 2 (volume : Measure (Point n)) :=
  (sobolevGradientBaseCLM hk i H) • (sobolevWordVolumeCLM [j] R)

theorem highDensityFirst_bound {n k : ℕ} [NeZero n] (hk : (n : ℝ) < 2 * k)
    (i j : Fin n) (H R : W^{k+1,2}(ℝ^n)) :
    ‖highDensityFirst hk i j H R‖ ≤ densityGradientSize hk H * ‖R‖ := by
  have hg : ‖sobolevGradientBaseCLM hk i H‖ ≤ densityGradientSize hk H := by
    change ‖(sobolevGradientHomogeneousCLM hk (Nat.zero_le k) i H).val.1‖ ≤ _
    rw [sobolevGradientHomogeneousCLM_base]
    exact Finset.single_le_sum (s := Finset.univ) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
  have hr : ‖sobolevWordVolumeCLM [j] R‖ ≤ ‖R‖ := by
    change ‖wholeSpaceRowCLM 2 (wordCoordinateCLM (k+1) [j] R)‖ ≤ _
    exact (Lp.compMeasurePreservingₗᵢ ℝ id _).norm_map _ |>.le.trans (norm_wordCoordinateCLM_le _ R)
  apply (Lp.norm_smul_le _ _).trans
  exact mul_le_mul hg hr (norm_nonneg _) (Finset.sum_nonneg (fun _ _ => norm_nonneg _))

theorem highDensityFirst_continuous {n k : ℕ} [NeZero n] (hk : (n : ℝ) < 2 * k)
    (i j : Fin n) :
    Continuous (fun p : W^{k+1,2}(ℝ^n) × W^{k+1,2}(ℝ^n) => highDensityFirst hk i j p.1 p.2) :=
  (((ContinuousLinearMap.mul ℝ ℝ).holderL volume ∞ 2 2).continuous.comp
    ((sobolevGradientBaseCLM hk i).continuous.comp continuous_fst)).clm_apply
      ((sobolevWordVolumeCLM [j]).continuous.comp continuous_snd)

theorem highDensityFirst_smooth_ae {n k : ℕ} [NeZero n] (hk : (n : ℝ) < 2 * k)
    (i j : Fin n) (H R : W^{k+1,2}(ℝ^n)) (f g : Point n → ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hH : baseRepresentative H =ᵐ[volume] f) (hR : baseRepresentative R =ᵐ[volume] g) :
    (highDensityFirst hk i j H R : Point n → ℝ) =ᵐ[volume] fun x =>
      PDE.iteratedPartialDeriv [i] (fun y => f y * PDE.partialDeriv j g y) x -
        f x * PDE.partialDeriv j (PDE.iteratedPartialDeriv [i] g) x := by
  have hp := Lp.coeFn_lpSMul (r := 2) (sobolevGradientBaseCLM hk i H) (sobolevWordVolumeCLM [j] R)
  have hf' : (sobolevGradientBaseCLM hk i H : Point n → ℝ) =ᵐ[volume] PDE.partialDeriv i f :=
    sobolevGradientHomogeneousCLM_smooth_ae hk (Nat.zero_le k) i H f hf hH
  have hg' : (sobolevWordVolumeCLM [j] R : Point n → ℝ) =ᵐ[volume] PDE.partialDeriv j g := by
    simpa only [PDE.iteratedPartialDeriv] using sobolevWordVolumeCLM_smooth_ae R g hg hR [j] (by simp)
  filter_upwards [hp, hf', hg'] with x hx hfx hgx
  rw [highDensityFirst, hx, smul_eq_mul, Pi.mul_apply, hfx, hgx,
    smooth_transport_commutator_expansion [i] j f g hf hg x]
  simp only [transportSplits, derivativeSplits, List.map_nil, List.nil_append,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, PDE.iteratedPartialDeriv]

theorem highDensityFirst_test {n k : ℕ} [NeZero n] (hk : (n : ℝ) < 2 * k)
    (i j : Fin n) (H R : W^{k+1,2}(ℝ^n)) (φ : Test n) :
    testPairing 2 φ (highDensityFirst hk i j H R) = highDensityTransportTest hk H R [i] j φ :=
  sobolev_commutator_test_of_smooth hk [i] (by simp) j
    (fun p => highDensityFirst hk i j p.1 p.2) (highDensityFirst_continuous hk i j)
    (fun P Q f g hf hg hP hQ => highDensityFirst_smooth_ae hk i j P Q f g hf hg hP hQ) H R φ

theorem highDensityZero_test {n k : ℕ} [NeZero n] (hk : (n : ℝ) < 2 * k)
    (j : Fin n) (H R : W^{k+1,2}(ℝ^n)) (φ : Test n) :
    testPairing 2 φ (0 : Lp ℝ 2 (volume : Measure (Point n))) = highDensityTransportTest hk H R [] j φ := by
  apply sobolev_commutator_test_of_smooth hk [] (by simp) j (fun _ => 0) continuous_const
    (fun P Q f g hf hg hP hQ => ?_) H R φ
  filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure (Point n))] with x hx
  change (0 : Lp ℝ 2 (volume : Measure (Point n))) x = 0 at hx
  simpa only [PDE.iteratedPartialDeriv, sub_self] using hx

end
end EAS.HomogeneousEmbedding

#print axioms EAS.HomogeneousEmbedding.highDensityFirst_bound
#print axioms EAS.HomogeneousEmbedding.highDensityFirst_test
#print axioms EAS.HomogeneousEmbedding.highDensityZero_test
