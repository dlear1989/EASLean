import EASD.HighDensityWeakTesting

open MeasureTheory SobolevSpace SobolevSpace.GraphSpace EAS.MixedSobolev Filter
open EAS.HomogeneousInterpolation
open scoped ENNReal Sobolev Topology

namespace EAS.HomogeneousEmbedding
noncomputable section

/-- A continuous L2 expression that is the classical commutator on the smooth
core represents the distributional commutator for all original Hm data. -/
theorem sobolev_commutator_test_of_smooth {n k : ℕ} [NeZero n]
    (hk : (n : ℝ) < 2 * k) (α : List (Fin n)) (hα : α.length ≤ k+1) (j : Fin n)
    (W : W^{k+1,2}(ℝ^n) × W^{k+1,2}(ℝ^n) → Lp ℝ 2 (volume : Measure (Point n)))
    (hcont : Continuous W)
    (hW : ∀ (P Q : W^{k+1,2}(ℝ^n)) (f g : Point n → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) f → ContDiff ℝ (⊤ : ℕ∞) g →
      baseRepresentative P =ᵐ[volume] f → baseRepresentative Q =ᵐ[volume] g →
      (W (P,Q) : Point n → ℝ) =ᵐ[volume] fun x =>
        PDE.iteratedPartialDeriv α (fun y => f y * PDE.partialDeriv j g y) x -
          f x * PDE.partialDeriv j (PDE.iteratedPartialDeriv α g) x)
    (H R : W^{k+1,2}(ℝ^n)) (φ : Test n) :
    testPairing 2 φ (W (H,R)) = highDensityTransportTest hk H R α j φ := by
  have hsmooth (P Q : W^{k+1,2}(ℝ^n)) (f g : Point n → ℝ)
      (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
      (hP : baseRepresentative P =ᵐ[volume] f) (hQ : baseRepresentative Q =ᵐ[volume] g) :
      testPairing 2 φ (W (P,Q)) = highDensityTransportTest hk P Q α j φ := by
    rw [testPairing_apply, highDensityTransportTest_smooth hk P Q f g hf hg hP hQ α hα]
    have he := hW P Q f g hf hg hP hQ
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
  have hl := (((testPairing 2 φ).continuous.comp hcont).tendsto (H,R)).comp hjoint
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

#print axioms EAS.HomogeneousEmbedding.sobolev_commutator_test_of_smooth
