import EASD.HomogeneousLeibnizTerm

open MeasureTheory SobolevSpace SobolevSpace.Approximation Filter Set
open scoped ENNReal Topology

namespace EAS.HomogeneousInterpolation
noncomputable section

/-- Coercion of a finite L2 sum agrees a.e. with the sum of representatives. -/
theorem lp_list_sum_ae {n : ℕ} {ι : Type*} (L : List ι)
    (F : ι → Lp ℝ 2 (volume : Measure (Point n))) (f : ι → Point n → ℝ)
    (hf : ∀ i ∈ L, (F i : Point n → ℝ) =ᵐ[volume] f i) :
    ((L.map F).sum : Point n → ℝ) =ᵐ[volume] fun x => (L.map (fun i => f i x)).sum := by
  induction L with
  | nil => exact Lp.coeFn_zero ℝ 2 volume
  | cons i L ih =>
    have hi := hf i (by simp)
    have hs := ih (fun j hj => hf j (by simp [hj]))
    simp only [List.map_cons, List.sum_cons]
    filter_upwards [Lp.coeFn_add (F i) ((L.map F).sum), hi, hs] with x hx hix hsx
    change (F i + (L.map F).sum) x = _ at hx
    rw [hx]
    change F i x + (L.map F).sum x = _
    rw [hix, hsx]

/-- The base product and its complete ordered top Leibniz jet. -/
def homogeneousProductAmbient {n k : ℕ} [NeZero n] (hk : 0 < k)
    (U V : EAS.MixedSobolev.VelocitySpace n k ℝ) : EAS.MixedSobolev.Ambient n k ℝ :=
  ((ContinuousLinearMap.mul ℝ ℝ).holder ∞ U.val.1 V.val.1,
    fun a => ((derivativeSplits (List.ofFn a)).map
      (fun q => homogeneousLeibnizTermCLM hk q.1 q.2 U V)).sum)

/-- The ambient Leibniz construction is jointly continuous before imposing
weak-derivative compatibility. -/
theorem homogeneousProductAmbient_continuous {n k : ℕ} [NeZero n] (hk : 0 < k) :
    Continuous (fun p : EAS.MixedSobolev.VelocitySpace n k ℝ ×
      EAS.MixedSobolev.VelocitySpace n k ℝ => homogeneousProductAmbient hk p.1 p.2) := by
  let B : EAS.MixedSobolev.VelocitySpace n k ℝ →L[ℝ]
      Lp ℝ ∞ (volume : Measure (Point n)) :=
    (ContinuousLinearMap.fst ℝ (Lp ℝ ∞ (volume : Measure (Point n)))
      ((Fin k → Fin n) → Lp ℝ 2 (volume : Measure (Point n)))).comp
        (EAS.MixedSobolev.graph n k ℝ).subtypeL
  have hsum (L : List (List (Fin n) × List (Fin n))) :
      Continuous (fun p : EAS.MixedSobolev.VelocitySpace n k ℝ ×
          EAS.MixedSobolev.VelocitySpace n k ℝ =>
        (L.map (fun q => homogeneousLeibnizTermCLM hk q.1 q.2 p.1 p.2)).sum) := by
    induction L with
    | nil => exact continuous_const
    | cons q L ih =>
      simpa only [List.map_cons, List.sum_cons] using
        (homogeneousLeibnizTermCLM_continuous hk q.1 q.2).fun_add ih
  unfold homogeneousProductAmbient
  apply Continuous.prodMk
  · change Continuous (fun p : EAS.MixedSobolev.VelocitySpace n k ℝ × EAS.MixedSobolev.VelocitySpace n k ℝ =>
      ((ContinuousLinearMap.mul ℝ ℝ).holderL volume ∞ ∞ ∞)
      (B p.1) (B p.2))
    exact (((ContinuousLinearMap.mul ℝ ℝ).holderL volume ∞ ∞ ∞).continuous.comp
      (B.continuous.comp continuous_fst)).clm_apply (B.continuous.comp continuous_snd)
  · apply continuous_pi
    intro a
    exact hsum (derivativeSplits (List.ofFn a))

/-- The zero-order coordinate is the original pointwise product, a.e. -/
theorem homogeneousProductAmbient_base_ae {n k : ℕ} [NeZero n] (hk : 0 < k)
    (U V : EAS.MixedSobolev.VelocitySpace n k ℝ) :
    ((homogeneousProductAmbient hk U V).1 : Point n → ℝ) =ᵐ[volume]
      fun x => U.val.1 x * V.val.1 x :=
  (ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := ∞) U.val.1 V.val.1

/-- For smooth representatives the full top jet is the classical Leibniz jet. -/
theorem homogeneousProductAmbient_smooth_top_ae {n k : ℕ} [NeZero n] (hk : 0 < k)
    (U V : EAS.MixedSobolev.VelocitySpace n k ℝ) (f g : Point n → ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hU : (U.val.1 : Point n → ℝ) =ᵐ[volume] f) (hV : (V.val.1 : Point n → ℝ) =ᵐ[volume] g)
    (a : Fin k → Fin n) :
    ((homogeneousProductAmbient hk U V).2 a : Point n → ℝ) =ᵐ[volume]
      PDE.iteratedPartialDeriv (List.ofFn a) (fun x => f x * g x) := by
  have ht := lp_list_sum_ae (derivativeSplits (List.ofFn a))
    (fun q => homogeneousLeibnizTermCLM hk q.1 q.2 U V)
    (fun q x => PDE.iteratedPartialDeriv q.1 f x * PDE.iteratedPartialDeriv q.2 g x)
    (fun q hq => homogeneousLeibnizTermCLM_smooth_ae hk q.1 q.2
      (by simpa only [List.length_ofFn] using derivativeSplits_length hq) U V f g hf hg hU hV)
  apply ht.trans
  apply Filter.EventuallyEq.of_eq
  exact (funext (iteratedPartialDeriv_mul_eq_sum_split (List.ofFn a) f g hf hg)).symm

/-- The ambient product belongs to the actual weak graph whenever both bases
have smooth representatives. -/
theorem homogeneousProductAmbient_mem_smooth {n k : ℕ} [NeZero n] (hk : 0 < k)
    (U V : EAS.MixedSobolev.VelocitySpace n k ℝ) (f g : Point n → ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hU : (U.val.1 : Point n → ℝ) =ᵐ[volume] f) (hV : (V.val.1 : Point n → ℝ) =ᵐ[volume] g) :
    homogeneousProductAmbient hk U V ∈ EAS.MixedSobolev.graph n k ℝ := by
  have hb : ((homogeneousProductAmbient hk U V).1 : Point n → ℝ) =ᵐ[volume]
      fun x => f x * g x := by
    filter_upwards [homogeneousProductAmbient_base_ae hk U V, hU, hV] with x hx hfx hgx
    rw [hx, hfx, hgx]
  apply (EAS.MixedSobolev.mem_graph_iff_weak _).mpr
  intro a
  apply (SobolevSpace.VectorValued.hasWeakDerivativeOn_iteratedPartialDeriv
    (hf.mul hg) (List.ofFn a)).congr_ae
  · simpa only [domainMeasure, TopologicalSpace.Opens.coe_top, Measure.restrict_univ] using hb.symm
  · simpa only [domainMeasure, TopologicalSpace.Opens.coe_top, Measure.restrict_univ] using
      (homogeneousProductAmbient_smooth_top_ae hk U V f g hf hg hU hV a).symm

/-- Full weak Leibniz compatibility for the original bounded homogeneous data,
obtained by strong approximation and closedness of the genuine mixed graph.
The velocity itself is never put in L2. -/
theorem homogeneousProductAmbient_mem {n k : ℕ} [NeZero n] (hk0 : 0 < k)
    (hk : (n : ℝ) < 2 * k) (μ : Mollifier n)
    (U V : EAS.MixedSobolev.VelocitySpace n k ℝ) :
    homogeneousProductAmbient hk0 U V ∈ EAS.MixedSobolev.graph n k ℝ := by
  have hU := scalar_homogeneous_mollification_tendsto hk μ U
  have hV := scalar_homogeneous_mollification_tendsto hk μ V
  have ht := (homogeneousProductAmbient_continuous hk0).tendsto (U, V) |>.comp (hU.prodMk_nhds hV)
  apply (EAS.MixedSobolev.graph_closed (F := ℝ) n k).mem_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hεpos : 0 < ε := hε
  change homogeneousProductAmbient hk0 (EAS.MixedSobolev.mollifyVelocityReal μ ε U)
    (EAS.MixedSobolev.mollifyVelocityReal μ ε V) ∈ EAS.MixedSobolev.graph n k ℝ
  simp only [EAS.MixedSobolev.mollifyVelocityReal, dite_eq_left hεpos]
  apply homogeneousProductAmbient_mem_smooth hk0
    (EAS.MixedSobolev.mollifyVelocity μ hεpos U) (EAS.MixedSobolev.mollifyVelocity μ hεpos V)
    (mollifyVector μ ε U.val.1) (mollifyVector μ ε V.val.1)
    (mollifyVector_contDiff_of_pos μ hεpos U.val.1 ((Lp.memLp U.val.1).locallyIntegrable le_top))
    (mollifyVector_contDiff_of_pos μ hεpos V.val.1 ((Lp.memLp V.val.1).locallyIntegrable le_top))
    (EAS.MixedSobolev.mollifyBase_ae μ hεpos U.val.1)
    (EAS.MixedSobolev.mollifyBase_ae μ hεpos V.val.1)

/-- The actual homogeneous product graph, with all weak top derivatives retained. -/
def homogeneousProduct {n k : ℕ} [NeZero n] (hk0 : 0 < k)
    (hk : (n : ℝ) < 2 * k) (μ : Mollifier n)
    (U V : EAS.MixedSobolev.VelocitySpace n k ℝ) : EAS.MixedSobolev.VelocitySpace n k ℝ :=
  ⟨homogeneousProductAmbient hk0 U V, homogeneousProductAmbient_mem hk0 hk μ U V⟩

end
end EAS.HomogeneousInterpolation

#print axioms EAS.HomogeneousInterpolation.homogeneousProductAmbient_continuous
#print axioms EAS.HomogeneousInterpolation.homogeneousProductAmbient_base_ae
#print axioms EAS.HomogeneousInterpolation.homogeneousProductAmbient_mem_smooth
#print axioms EAS.HomogeneousInterpolation.homogeneousProductAmbient_mem
#print axioms EAS.HomogeneousInterpolation.homogeneousProduct
