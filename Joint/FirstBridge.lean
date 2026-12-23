import EASD.UniqueAlignment
import EASD.PhysicalAlignmentPDE
import PDE.Spaces.Sobolev.Inequalities.Morrey.Endpoint.WeakGradient
import PDE.Spaces.Sobolev.Calculus.LipschitzCompactSupport
import EAS.CoordinateDual

namespace EAS.SecondReview

open MeasureTheory Set Metric
open SobolevSpace
open scoped NNReal Sobolev

noncomputable section
variable {d : ℕ} {σ M U : ℝ} {K : ℝ≥0}
local notation "X" => OriginSpace d

/-- Copied verbatim from SecondRepresentatives.lean. -/
def dimScale (d : ℕ) (K : ℝ≥0) : ℝ≥0 := ∑ _ : Fin (d+1), K

/-- Copied verbatim from SecondRepresentatives.lean. -/
def First (f : X → ℝ) (g : Fin (d+1) → X → ℝ) (K : ℝ≥0) : Prop :=
  (∀ i, HasWeakDerivativeOn univ [i] f (g i)) ∧ ∀ i, ∀ᵐ x ∂volume, ‖g i x‖ ≤ (K:ℝ)

/-- Copied verbatim from SecondRepresentatives.lean. -/
theorem First.rep {f : X → ℝ} {g : Fin (d+1) → X → ℝ}
    (h : First f g K) :
    ∃ r : X → ℝ, LipschitzWith (dimScale d K) r ∧ r =ᵐ[volume] f := by
  have hf := (h.1 0).locallyIntegrable_f
  simp only [locallyIntegrableOn_univ] at hf
  exact SobolevSpace.exists_lipschitzWith_ae_eq_of_weak_derivative_bound hf g h.1
    (fun _ => K) h.2

/-- Copied verbatim from SecondRepresentatives.lean. -/
theorem uniform_rep {f r : X → ℝ} (hc : Continuous r) (he : r =ᵐ[volume] f)
    (hb : ∀ᵐ x ∂volume, ‖f x‖ ≤ M) (x : X) : |r x| ≤ M := by
  have ha : (fun y => max ‖r y‖ M) =ᵐ[volume] fun _ => M := by
    filter_upwards [hb,he] with y hy h
    exact max_eq_right (h.symm ▸ hy)
  rw [← Real.norm_eq_abs]
  exact max_eq_right_iff.mp (congrFun (Measure.eq_of_ae_eq ha
    (hc.norm.max continuous_const) continuous_const) x)

/-- Packaging bridge for paper eq:A-first-full, using only first weak derivatives:
the Lipschitz bound `alignment_first` of the physical alignment map is turned into
componentwise weak first derivatives by Rademacher.  No mollification or derivative
of the density is required. -/
theorem alignment_first_full
    (hs : 0 < σ) (hd : σ < (d:ℝ)+1)
    {ρ : X → ℝ} {u : X → X} {g : Fin (d+1) → Fin (d+1) → X → ℝ}
    (hi : Integrable ρ)
    (hm : ∀ᵐ a ∂volume, ‖ρ a‖ ≤ M)
    (hu : ∀ᵐ a ∂volume, ‖u a‖ ≤ U)
    (hg : ∀ l, First (fun x => (u x) l) (g l) K) :
    let n := ((d+1:ℕ):ℝ)
    let L := EAS.Mild.kernelSize σ (max M 0) ρ
    (∀ᵐ x ∂volume, ‖EAS.HomogeneousInterpolation.physicalAlignment σ ρ u x‖ ≤
      L * (2 * (n * max U 0))) ∧
    ∀ l i : Fin (d+1), ∃ b : X → ℝ,
      HasWeakDerivativeOn univ [i]
        (fun x => EAS.HomogeneousInterpolation.physicalAlignment σ ρ u x l) b ∧
      ∀ᵐ x ∂volume, ‖b x‖ ≤ 2 * (σ+1) * L * (n * (n * K)) := by
  classical
  let N : ℝ := max M 0
  let V : ℝ := max U 0
  have hN0 : 0 ≤ N := le_max_right _ _
  have hV0 : 0 ≤ V := le_max_right _ _
  let s : Set X := {x | ¬ ‖ρ x‖ ≤ M}
  let ρ0 : X → ℝ := fun x => if x ∈ s then 0 else ρ x
  have hρ0_eq : ρ0 =ᵐ[volume] ρ := by
    filter_upwards [hm] with x hx
    have hxnot : x ∉ s := by simpa [s] using hx
    simp only [ρ0, hxnot, ite_false]
  have hρ0_b : ∀ x, |ρ0 x| ≤ N := by
    intro x
    by_cases hx : x ∈ s
    · simp only [ρ0, hx, ite_true, abs_zero]
      exact hN0
    · have hxle : ‖ρ x‖ ≤ M := by simpa [s] using hx
      simp only [ρ0, hx, ite_false]
      rw [← Real.norm_eq_abs]
      exact hxle.trans (le_max_left M 0)
  have hi0 : Integrable ρ0 := hi.congr hρ0_eq.symm
  choose r hrLip hrEq using fun l => First.rep (hg l)
  have hr_b (l : Fin (d+1)) : ∀ x, |r l x| ≤ V := by
    apply uniform_rep (hrLip l).continuous (hrEq l)
    filter_upwards [hu] with x hx
    exact (PiLp.norm_apply_le (u x) l).trans (hx.trans (le_max_left U 0))
  let u0 : X → X := fun x => WithLp.toLp 2 (fun l => r l x)
  have hu0_eq : u0 =ᵐ[volume] u := by
    have hall : ∀ᵐ x ∂volume, ∀ l, r l x = (u x) l := ae_all_iff.mpr hrEq
    filter_upwards [hall] with x hx
    ext l
    simpa only [u0] using hx l
  have hu0_lip : LipschitzWith ((((d+1:ℕ):ℝ≥0) * dimScale d K)) u0 := by
    apply EAS.CoordinateLipschitz.of_components
    intro l
    simpa only [u0] using hrLip l
  have hu0_bound : ∀ x, ‖u0 x‖ ≤ (((d+1:ℕ):ℝ) * V) := by
    intro x
    calc
      ‖u0 x‖ ≤ ∑ l : Fin (d+1), |(u0 x) l| :=
        EAS.CoordinateLipschitz.norm_le_sum_abs (u0 x)
      _ ≤ ∑ _l : Fin (d+1), V := by
        apply Finset.sum_le_sum
        intro l _
        simpa only [u0] using hr_b l x
      _ = (((d+1:ℕ):ℝ) * V) := by simp
  let A : ℝ≥0 := (((d+1:ℕ):ℝ≥0) * dimScale d K)
  have hVecLip (x z : X) :
      ‖EAS.HomogeneousInterpolation.physicalAlignment σ ρ0 u0 x -
          EAS.HomogeneousInterpolation.physicalAlignment σ ρ0 u0 z‖ ≤
        2 * (σ+1) * EAS.Mild.kernelSize σ N ρ0 * (A:ℝ) * ‖x-z‖ := by
    have hd' : σ < ((d+1:ℕ):ℝ) := by simpa only [Nat.cast_add, Nat.cast_one] using hd
    simpa only [A] using
      (EAS.Mild.alignment_first (n := d+1) (σ := σ) (M := N) (V := (((d+1:ℕ):ℝ)*V))
        (A := A) (u := u0) (ρ := ρ0)
        hs hd' hi0 hρ0_b hu0_lip hu0_bound x z)
  have hnear_nonneg : 0 ≤ ∫ z : X, EAS.HomogeneousInterpolation.nearKernel σ z :=
    integral_nonneg (fun z => by
      unfold EAS.HomogeneousInterpolation.nearKernel
      exact Set.indicator_nonneg (fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) z)
  have hmass_nonneg : 0 ≤ ∫ y : X, |ρ0 y| := integral_nonneg (fun _ => abs_nonneg _)
  have hkernel_nonneg : 0 ≤ EAS.Mild.kernelSize σ N ρ0 := by
    unfold EAS.Mild.kernelSize
    exact add_nonneg (mul_nonneg hN0 hnear_nonneg) hmass_nonneg
  let B : ℝ := 2 * (σ+1) * EAS.Mild.kernelSize σ N ρ0 * (A:ℝ)
  have hB0 : 0 ≤ B := by
    unfold B
    exact mul_nonneg (mul_nonneg (by linarith) hkernel_nonneg) A.coe_nonneg
  let Bnn : ℝ≥0 := ⟨B,hB0⟩
  have hvec_eq :
      EAS.HomogeneousInterpolation.physicalAlignment σ ρ u =ᵐ[volume]
        EAS.HomogeneousInterpolation.physicalAlignment σ ρ0 u0 := by
    exact EAS.HomogeneousInterpolation.physicalAlignment_congr (n := d+1) (σ := σ)
      (ρ := ρ) (r := ρ0) (u := u) (v := u0) hρ0_eq.symm hu0_eq.symm
  have hmass : (∫ y, |ρ0 y|) = ∫ y, |ρ y| := integral_congr_ae (hρ0_eq.fun_comp abs)
  have he : EAS.Mild.kernelSize σ N ρ0 = EAS.Mild.kernelSize σ N ρ := by
    unfold EAS.Mild.kernelSize
    rw [hmass]
  constructor
  · filter_upwards [hvec_eq] with x hx
    rw [hx]
    have hd' : σ < ((d+1:ℕ):ℝ) := by simpa using hd
    have hz := (EAS.HomogeneousInterpolation.alignment_zero hs hd' hi0 hρ0_b
      hu0_lip.continuous hu0_bound x).2
    rw [hmass] at hz
    exact hz
  intro l i
  let gl : X → ℝ := fun x => EAS.HomogeneousInterpolation.physicalAlignment σ ρ0 u0 x l
  have hgl_lip : LipschitzWith Bnn gl := by
    apply LipschitzWith.of_dist_le_mul
    intro x z
    rw [Real.dist_eq, dist_eq_norm]
    change |EAS.HomogeneousInterpolation.physicalAlignment σ ρ0 u0 x l -
        EAS.HomogeneousInterpolation.physicalAlignment σ ρ0 u0 z l| ≤ B * ‖x-z‖
    have hcomp : |EAS.HomogeneousInterpolation.physicalAlignment σ ρ0 u0 x l -
        EAS.HomogeneousInterpolation.physicalAlignment σ ρ0 u0 z l| ≤
        ‖EAS.HomogeneousInterpolation.physicalAlignment σ ρ0 u0 x -
          EAS.HomogeneousInterpolation.physicalAlignment σ ρ0 u0 z‖ := by
      simpa only [PiLp.sub_apply, Real.norm_eq_abs] using
        (PiLp.norm_apply_le (EAS.HomogeneousInterpolation.physicalAlignment σ ρ0 u0 x -
          EAS.HomogeneousInterpolation.physicalAlignment σ ρ0 u0 z) l)
    exact hcomp.trans (by simpa only [B] using hVecLip x z)
  have hweak :=
    SobolevSpace.GraphSpace.hasWeakDerivativeOn_partialDeriv_of_lipschitzWith (hgl_lip) i
  have hder_b : ∀ᵐ x ∂volume, ‖(∂[i] gl) x‖ ≤ (Bnn:ℝ) := by
    filter_upwards with x
    calc
      ‖(∂[i] gl) x‖ = ‖fderiv ℝ gl x (EuclideanSpace.single i 1)‖ := rfl
      _ ≤ ‖fderiv ℝ gl x‖ * ‖(EuclideanSpace.single i 1 : X)‖ :=
        (fderiv ℝ gl x).le_opNorm _
      _ ≤ (Bnn:ℝ) * 1 := by
        rw [PiLp.norm_single, norm_one]
        exact mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hgl_lip) (by positivity)
      _ = (Bnn:ℝ) := mul_one _
  have heq_comp : gl =ᵐ[volume]
      (fun x => EAS.HomogeneousInterpolation.physicalAlignment σ ρ u x l) := by
    filter_upwards [hvec_eq] with x hx
    exact congrArg (fun v : X => v l) hx.symm
  have heq_comp' : gl =ᵐ[domainMeasure (d+1) univ]
      (fun x => EAS.HomogeneousInterpolation.physicalAlignment σ ρ u x l) := by
    simpa only [domainMeasure, Measure.restrict_univ] using heq_comp
  refine ⟨∂[i] gl, hweak.congr_ae heq_comp' Filter.EventuallyEq.rfl, ?_⟩
  change ∀ᵐ x ∂volume, ‖(∂[i] gl) x‖ ≤ B at hder_b
  simpa [B,he,A,dimScale,N] using hder_b

theorem first_alignment_weak_bound
    (hs : 0 < σ) (hd : σ < (d:ℝ)+1)
    {ρ : X → ℝ} {u : X → X} {g : Fin (d+1) → Fin (d+1) → X → ℝ}
    (hi : Integrable ρ)
    (hm : ∀ᵐ a ∂volume, ‖ρ a‖ ≤ M)
    (hu : ∀ᵐ a ∂volume, ‖u a‖ ≤ U)
    (hg : ∀ l, First (fun x => (u x) l) (g l) K) :
    ∃ C : ℝ≥0, ∀ (l i : Fin (d+1)), ∃ b : X → ℝ,
      HasWeakDerivativeOn univ [i]
        (fun x => EAS.HomogeneousInterpolation.physicalAlignment σ ρ u x l) b ∧
      ∀ᵐ x ∂volume, ‖b x‖ ≤ (C:ℝ) := by
  obtain ⟨_,hb⟩ := alignment_first_full hs hd hi hm hu hg
  let n := ((d+1:ℕ):ℝ)
  let c := 2 * (σ+1) * EAS.Mild.kernelSize σ (max M 0) ρ * (n * (n * K))
  refine ⟨c.toNNReal, fun l i => ?_⟩
  obtain ⟨b,hb',h⟩ := hb l i
  exact ⟨b,hb',h.mono fun _ hx => hx.trans (Real.le_coe_toNNReal c)⟩

end
end EAS.SecondReview
#print axioms EAS.SecondReview.first_alignment_weak_bound

#print axioms EAS.SecondReview.alignment_first_full
