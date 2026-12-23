import EASD.HighDensitySmoothIdentity
import EASD.TransportTestProducts

open MeasureTheory SobolevSpace SobolevSpace.GraphSpace EAS.MixedSobolev Filter
open EAS.HomogeneousInterpolation
open scoped ENNReal Sobolev Topology

namespace EAS.HomogeneousEmbedding
noncomputable section

/-- The original Sobolev gradient as a bounded continuous linear coordinate. -/
def sobolevGradientBaseCLM {n k : ℕ} [NeZero n] (hk : (n : ℝ) < 2 * k) (i : Fin n) :
    W^{k+1,2}(ℝ^n) →L[ℝ] Lp ℝ ∞ (volume : Measure (Point n)) :=
  (sobolevBoundedBaseCLM hk).comp (partialDerivCLM i)

/-- Weak density coordinates with the domain measure pulled back to volume. -/
def sobolevWordVolumeCLM {n m : ℕ} (α : List (Fin n)) :
    W^{m,2}(ℝ^n) →L[ℝ] Lp ℝ 2 (volume : Measure (Point n)) :=
  (wholeSpaceRowCLM 2).comp (wordCoordinateCLM m α)

def highDensityTransportTest {n k : ℕ} [NeZero n] (hk : (n : ℝ) < 2 * k)
    (H R : W^{k+1,2}(ℝ^n)) (α : List (Fin n)) (j : Fin n) (φ : Test n) : ℝ :=
  (-1 : ℝ) ^ α.length * testedProductCLM ∞ 2 2 (VectorValued.iteratedPartialDerivTest α φ)
      (sobolevBoundedBaseCLM (by push_cast; linarith) H) (sobolevWordVolumeCLM [j] R) +
    testedProductCLM ∞ 2 2 φ (sobolevGradientBaseCLM hk j H) (sobolevWordVolumeCLM α R) +
    testedProductCLM ∞ 2 2 (VectorValued.iteratedPartialDerivTest [j] φ)
      (sobolevBoundedBaseCLM (by push_cast; linarith) H) (sobolevWordVolumeCLM α R)

theorem highDensityTransportTest_continuous {n k : ℕ} [NeZero n]
    (hk : (n : ℝ) < 2 * k) (α : List (Fin n)) (j : Fin n) (φ : Test n) :
    Continuous (fun p : W^{k+1,2}(ℝ^n) × W^{k+1,2}(ℝ^n) => highDensityTransportTest hk p.1 p.2 α j φ) := by
  have ht (B : W^{k+1,2}(ℝ^n) →L[ℝ] Lp ℝ ∞ (volume : Measure (Point n)))
      (β : List (Fin n)) (ψ : Test n) :
      Continuous (fun p : W^{k+1,2}(ℝ^n) × W^{k+1,2}(ℝ^n) =>
        testedProductCLM ∞ 2 2 ψ (B p.1) (sobolevWordVolumeCLM β p.2)) :=
    (((testedProductCLM ∞ 2 2 ψ).continuous.comp (B.continuous.comp continuous_fst)).clm_apply
      ((sobolevWordVolumeCLM β).continuous.comp continuous_snd))
  exact ((ht _ [j] _).const_mul _).fun_add (ht _ α φ) |>.fun_add (ht _ α _)

theorem sobolevWordVolumeCLM_smooth_ae {n m : ℕ} (R : W^{m,2}(ℝ^n))
    (g : Point n → ℝ) (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hR : baseRepresentative R =ᵐ[volume] g)
    (α : List (Fin n)) (hα : α.length ≤ m) :
    (sobolevWordVolumeCLM α R : Point n → ℝ) =ᵐ[volume] PDE.iteratedPartialDeriv α g :=
  (wholeSpaceRowCLM_ae 2 _).trans (wordCoordinate_smooth_ae R g hg hR α hα)

theorem highDensityTransportTest_smooth {n k : ℕ} [NeZero n] (hk : (n : ℝ) < 2 * k)
    (H R : W^{k+1,2}(ℝ^n)) (f g : Point n → ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hH : baseRepresentative H =ᵐ[volume] f) (hR : baseRepresentative R =ᵐ[volume] g)
    (α : List (Fin n)) (hα : α.length ≤ k+1) (j : Fin n) (φ : Test n) :
    highDensityTransportTest hk H R α j φ =
      (-1 : ℝ) ^ α.length * (∫ x, PDE.iteratedPartialDeriv α φ.toFun x * (f x * PDE.partialDeriv j g x)) +
      (∫ x, φ x * (PDE.partialDeriv j f x * PDE.iteratedPartialDeriv α g x)) +
      ∫ x, PDE.partialDeriv j φ.toFun x * (f x * PDE.iteratedPartialDeriv α g x) := by
  have hbase := (sobolevBoundedBaseCLM_ae (by push_cast; linarith : (n : ℝ) < 2 * (k+1 : ℕ)) H).trans hH
  have hgrad : (sobolevGradientBaseCLM hk j H : Point n → ℝ) =ᵐ[volume] PDE.partialDeriv j f :=
    sobolevGradientHomogeneousCLM_smooth_ae hk (Nat.zero_le k) j H f hf hH
  have hfirst : (sobolevWordVolumeCLM [j] R : Point n → ℝ) =ᵐ[volume] PDE.partialDeriv j g := by
    simpa only [PDE.iteratedPartialDeriv] using sobolevWordVolumeCLM_smooth_ae R g hg hR [j] (by simp)
  unfold highDensityTransportTest
  rw [testedProductCLM_apply_ae ∞ 2 2 _ _ _ f (PDE.partialDeriv j g) hbase hfirst,
    testedProductCLM_apply_ae ∞ 2 2 _ _ _ (PDE.partialDeriv j f) _ hgrad
      (sobolevWordVolumeCLM_smooth_ae R g hg hR α hα),
    testedProductCLM_apply_ae ∞ 2 2 _ _ _ f _ hbase (sobolevWordVolumeCLM_smooth_ae R g hg hR α hα)]
  rfl

/-- The all-orders high remainder represents the distributional commutator
for the original weak Sobolev data, obtained by joint Hm approximation. -/
theorem highDensityWord_test {n k s : ℕ} [NeZero n]
    (hk : (n : ℝ) < 2 * k) (hs0 : 0 < s) (hs : s ≤ k)
    (H R : W^{k+1,2}(ℝ^n)) (α : List (Fin n)) (hα : α.length = s+1) (j : Fin n) (φ : Test n) :
    testPairing 2 φ (highDensityWord hk hs0 hs α j H R) = highDensityTransportTest hk H R α j φ := by
  have hsmooth (P Q : W^{k+1,2}(ℝ^n)) (f g : Point n → ℝ)
      (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
      (hP : baseRepresentative P =ᵐ[volume] f) (hQ : baseRepresentative Q =ᵐ[volume] g) :
      testPairing 2 φ (highDensityWord hk hs0 hs α j P Q) = highDensityTransportTest hk P Q α j φ := by
    rw [testPairing_apply, highDensityTransportTest_smooth hk P Q f g hf hg hP hQ α (by omega)]
    have he := highDensityWord_smooth_ae hk hs0 hs P Q f g hf hg hP hQ α hα j
    calc
      _ = ∫ x, φ x * (PDE.iteratedPartialDeriv α (fun y => f y * PDE.partialDeriv j g y) x -
          f x * PDE.partialDeriv j (PDE.iteratedPartialDeriv α g) x) := by
        apply integral_congr_ae
        filter_upwards [he] with x hx
        simp only [smul_eq_mul, hx]
      _ = _ := smooth_transport_test f g hf hg α j φ
  obtain ⟨f, hf, hc, hconv⟩ := globalApproximation_WkpSpace (p := (2 : ℝ≥0∞))
    (Approximation.standardMollifier n) (by norm_num) (k+1) H
  obtain ⟨g, hg, gc, gconv⟩ := globalApproximation_WkpSpace (p := (2 : ℝ≥0∞))
    (Approximation.standardMollifier n) (by norm_num) (k+1) R
  let P (l : ℕ) : W^{k+1,2}(ℝ^n) := mkWkpSpaceOnOfContDiff (f l) (hf l) (hc l)
  let Q (l : ℕ) : W^{k+1,2}(ℝ^n) := mkWkpSpaceOnOfContDiff (g l) (hg l) (gc l)
  have hp : Tendsto P atTop (𝓝 H) := tendsto_iff_norm_sub_tendsto_zero.mpr hconv
  have hq : Tendsto Q atTop (𝓝 R) := tendsto_iff_norm_sub_tendsto_zero.mpr gconv
  have hjoint := hp.prodMk_nhds hq
  have hl := (((testPairing 2 φ).continuous.comp (highDensityWord_continuous hk hs0 hs α j)).tendsto (H,R)).comp hjoint
  have hr := ((highDensityTransportTest_continuous hk α j φ).tendsto (H,R)).comp hjoint
  apply tendsto_nhds_unique hl
  apply hr.congr'
  exact Eventually.of_forall (fun l => (hsmooth (P l) (Q l) (f l) (g l) (hf l) (hg l)
    (by simpa only [P, baseRepresentative, baseIndex_toList, PDE.iteratedPartialDeriv, domainMeasure, Measure.restrict_univ]
      using mkWkpSpaceOnOfContDiff_apply_ae (Ω := Set.univ) (f l) (hf l) (hc l) (baseIndex n (k+1)))
    (by simpa only [Q, baseRepresentative, baseIndex_toList, PDE.iteratedPartialDeriv, domainMeasure, Measure.restrict_univ]
      using mkWkpSpaceOnOfContDiff_apply_ae (Ω := Set.univ) (g l) (hg l) (gc l) (baseIndex n (k+1)))).symm)

end
end EAS.HomogeneousEmbedding

#print axioms EAS.HomogeneousEmbedding.highDensityTransportTest_continuous
#print axioms EAS.HomogeneousEmbedding.highDensityWord_test
