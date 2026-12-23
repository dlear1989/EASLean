import EASD.HomogeneousSpace
import EASD.HomogeneousMembership
import PDE.Spaces.Sobolev.Approximation.VectorValued.Mollification.Graph

open MeasureTheory SobolevSpace.Approximation SobolevSpace.VectorValued Set Filter
open scoped ENNReal Topology Convolution

namespace EAS.MixedSobolev
noncomputable section

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

omit [NormedSpace ℝ F] [CompleteSpace F] in
/-- The canonical L∞ representative is essentially bounded by its L∞ norm. -/
theorem base_ae_bound {n : ℕ} (f : Lp F ⊤ (volume : Measure (Point n))) :
    ∀ᵐ x ∂volume, ‖f x‖ ≤ ‖f‖ := by
  have h : ∀ᵐ x ∂volume, ‖f x‖ₑ ≤ eLpNorm f ⊤ volume := by
    simpa only [eLpNorm_exponent_top (Lp.aestronglyMeasurable f)] using
      (ae_le_eLpNormEssSup (f := (f : Point n → F)) (μ := volume))
  filter_upwards [h] with x hx
  simpa only [toReal_eNorm, Lp.norm_def] using ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) hx

/-- Regularized base coordinate stays in L∞ without requiring the original base in L². -/
def mollifyBase {n : ℕ} (μ : Mollifier n) {ε : ℝ} (hε : 0 < ε)
    (f : Lp F ⊤ (volume : Measure (Point n))) : Lp F ⊤ (volume : Measure (Point n)) :=
  (show MemLp (mollifyVector μ ε f) ⊤ volume from
    (EAS.DataApproximation.mollifyVector_Linfty_bound μ hε
      ((Lp.memLp f).locallyIntegrable le_top) (base_ae_bound f)).trans_lt
        ENNReal.ofReal_lt_top).toLp (mollifyVector μ ε f)

/-- The top derivative coordinate uses the ordinary L² convolution. -/
def mollifyTop {n : ℕ} (μ : Mollifier n) {ε : ℝ} (hε : 0 < ε)
    (f : Lp F 2 (volume : Measure (Point n))) : Lp F 2 (volume : Measure (Point n)) :=
  (SobolevSpace.VectorValued.memLp_mollifyVector μ hε (by norm_num) (Lp.memLp f)).toLp
    (mollifyVector μ ε f)

theorem mollifyBase_ae {n : ℕ} (μ : Mollifier n) {ε : ℝ} (hε : 0 < ε)
    (f : Lp F ⊤ (volume : Measure (Point n))) :
    (mollifyBase μ hε f : Point n → F) =ᵐ[volume] mollifyVector μ ε f :=
  by
    unfold mollifyBase
    exact MemLp.coeFn_toLp _

omit [CompleteSpace F] in
theorem mollifyTop_ae {n : ℕ} (μ : Mollifier n) {ε : ℝ} (hε : 0 < ε)
    (f : Lp F 2 (volume : Measure (Point n))) :
    (mollifyTop μ hε f : Point n → F) =ᵐ[volume] mollifyVector μ ε f :=
  by
    unfold mollifyTop
    exact MemLp.coeFn_toLp _

theorem norm_mollifyBase_le {n : ℕ} (μ : Mollifier n) {ε : ℝ} (hε : 0 < ε)
    (f : Lp F ⊤ (volume : Measure (Point n))) : ‖mollifyBase μ hε f‖ ≤ ‖f‖ := by
  rw [Lp.norm_def, eLpNorm_congr_ae (mollifyBase_ae μ hε f)]
  have h := EAS.DataApproximation.mollifyVector_Linfty_bound μ hε
    ((Lp.memLp f).locallyIntegrable le_top) (base_ae_bound f)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq (ENNReal.toReal_ofReal (norm_nonneg f))

omit [CompleteSpace F] in
theorem norm_mollifyTop_le {n : ℕ} (μ : Mollifier n) {ε : ℝ} (hε : 0 < ε)
    (f : Lp F 2 (volume : Measure (Point n))) : ‖mollifyTop μ hε f‖ ≤ ‖f‖ := by
  rw [Lp.norm_def, eLpNorm_congr_ae (mollifyTop_ae μ hε f), Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f)
    (MollifyLp.eLpNorm_mollifyVector_le μ hε (by norm_num) (Lp.memLp f))

/-- A common convolution preserves every genuine top-order weak derivative. -/
theorem velocity_mollify_compatible {n k : ℕ} (μ : Mollifier n) {ε : ℝ} (hε : 0 < ε)
    (U : VelocitySpace n k F) :
    (mollifyBase μ hε U.val.1, fun a => mollifyTop μ hε (U.val.2 a)) ∈ graph n k F := by
  apply (mem_graph_iff_weak _).mpr
  intro a
  have hw := ((mem_graph_iff_weak U.val).mp U.property a).mollifyVector μ hε
  apply hw.congr_ae
  · simpa only [SobolevSpace.domainMeasure, TopologicalSpace.Opens.coe_top, Measure.restrict_univ]
      using (mollifyBase_ae μ hε U.val.1).symm
  · simpa only [SobolevSpace.domainMeasure, TopologicalSpace.Opens.coe_top, Measure.restrict_univ]
      using (mollifyTop_ae μ hε (U.val.2 a)).symm

/-- Mollification of the complete mixed-exponent velocity graph. -/
def mollifyVelocity {n k : ℕ} (μ : Mollifier n) {ε : ℝ} (hε : 0 < ε)
    (U : VelocitySpace n k F) : VelocitySpace n k F :=
  ⟨(mollifyBase μ hε U.val.1, fun a => mollifyTop μ hε (U.val.2 a)),
    velocity_mollify_compatible μ hε U⟩

/-- The complete homogeneous graph norm does not increase. -/
theorem norm_mollifyVelocity_le {n k : ℕ} (μ : Mollifier n) {ε : ℝ} (hε : 0 < ε)
    (U : VelocitySpace n k F) : ‖mollifyVelocity μ hε U‖ ≤ ‖U‖ := by
  change max ‖mollifyBase μ hε U.val.1‖ ‖fun a => mollifyTop μ hε (U.val.2 a)‖ ≤
    max ‖U.val.1‖ ‖U.val.2‖
  apply max_le
  · exact (norm_mollifyBase_le μ hε U.val.1).trans (le_max_left _ _)
  · apply le_trans (b := ‖U.val.2‖) _ (le_max_right _ _)
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg U.val.2)).mpr
      fun a => (norm_mollifyTop_le μ hε (U.val.2 a)).trans (norm_le_pi_norm U.val.2 a)

/-- L∞ convergence is stated with a uniformly continuous representative of the class. -/
theorem mollifyBase_tendsto {n : ℕ} (μ : Mollifier n)
    (f : Lp F ⊤ (volume : Measure (Point n))) (v : Point n → F)
    (hfv : (f : Point n → F) =ᵐ[volume] v) (hv : UniformContinuous v)
    (ε : ℕ → ℝ) (hε : ∀ i, 0 < ε i) (hε0 : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun i => mollifyBase μ (hε i) f) atTop (𝓝 f) := by
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ f).mpr
  have hright : Tendsto ε atTop (nhdsWithin 0 (Ioi 0)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hε0, Eventually.of_forall hε⟩
  apply ((EAS.DataApproximation.mollifyVector_Linfty μ hv).comp hright).congr'
  exact Eventually.of_forall fun i => by
    symm
    apply eLpNorm_congr_ae
    have heq := convolution_congr (f := scaled μ (ε i)) (ContinuousLinearMap.lsmul ℝ ℝ)
      EventuallyEq.rfl hfv
    filter_upwards [mollifyBase_ae μ (hε i) f, hfv] with x hx hy
    simp only [Pi.sub_apply]
    rw [hx, show mollifyVector μ (ε i) f x = mollifyVector μ (ε i) v x from congrFun heq x, hy]

/-- Strong convergence of each top-order L² coordinate. -/
theorem mollifyTop_tendsto {n : ℕ} (μ : Mollifier n)
    (f : Lp F 2 (volume : Measure (Point n)))
    (ε : ℕ → ℝ) (hε : ∀ i, 0 < ε i) (hε0 : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun i => mollifyTop μ (hε i) f) atTop (𝓝 f) := by
  let : MeasurableSpace F := borel F
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ f).mpr
  apply (mollifyVector_converges_Lp μ 2 (by norm_num) ε hε hε0 (Lp.memLp f)).congr'
  exact Eventually.of_forall fun i => by
    symm
    apply eLpNorm_congr_ae
    filter_upwards [mollifyTop_ae μ (hε i) f] with x hx
    simp only [Pi.sub_apply]
    rw [hx]

/-- Strong convergence in the complete L∞ ∩ dotH^k graph, using a uniformly
continuous representative only for its L∞ coordinate. -/
theorem mollifyVelocity_tendsto {n k : ℕ} (μ : Mollifier n) (U : VelocitySpace n k F)
    (v : Point n → F) (hvU : (U.val.1 : Point n → F) =ᵐ[volume] v)
    (hv : UniformContinuous v)
    (ε : ℕ → ℝ) (hε : ∀ i, 0 < ε i) (hε0 : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun i => mollifyVelocity μ (hε i) U) atTop (𝓝 U) := by
  apply tendsto_subtype_rng.mpr
  exact (mollifyBase_tendsto μ U.val.1 v hvU hv ε hε hε0).prodMk_nhds
    (tendsto_pi_nhds.mpr fun a => mollifyTop_tendsto μ (U.val.2 a) ε hε hε0)

end
end EAS.MixedSobolev

#print axioms EAS.MixedSobolev.velocity_mollify_compatible
#print axioms EAS.MixedSobolev.norm_mollifyVelocity_le

#print axioms EAS.MixedSobolev.mollifyVelocity_tendsto
