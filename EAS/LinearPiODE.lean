import Mathlib.Analysis.ODE.ExistUnique

namespace EAS.LinearPiODE

open Set Metric Filter
open scoped NNReal Topology

noncomputable def clip {ι : Type*} (R : ℝ) (hR : 0 ≤ R) (x : ι → ℝ) : ι → ℝ :=
  fun i => (projIcc (-R) R (by linarith) (x i)).val

theorem clip_lipschitz {ι : Type*} [Fintype ι] (R : ℝ) (hR : 0 ≤ R) :
    LipschitzWith 1 (clip (ι := ι) R hR) := by
  apply LipschitzWith.mk_one
  intro x y
  rw [dist_pi_le_iff dist_nonneg]
  intro i
  have h := (LipschitzWith.projIcc (show -R ≤ R by linarith)).dist_le_mul (x i) (y i)
  have hh : dist (clip R hR x i) (clip R hR y i) ≤ dist (x i) (y i) := by
    simpa only [clip, NNReal.coe_one, one_mul, Subtype.dist_eq] using h
  exact hh.trans (dist_le_pi_dist x y i)

@[simp] theorem clip_zero {ι : Type*} (R : ℝ) (hR : 0 ≤ R) :
    clip (ι := ι) R hR 0 = 0 := by
  ext i
  simp [clip, projIcc_of_mem, show (0 : ℝ) ∈ Icc (-R) R from ⟨neg_nonpos.mpr hR, hR⟩]

theorem clip_norm_le {ι : Type*} [Fintype ι] (R : ℝ) (hR : 0 ≤ R) (x : ι → ℝ) :
    ‖clip R hR x‖ ≤ ‖x‖ := by
  simpa only [clip_zero, dist_zero_right, NNReal.coe_one, one_mul] using (clip_lipschitz R hR).dist_le_mul x 0

theorem clip_bound {ι : Type*} [Fintype ι] (R : ℝ) (hR : 0 ≤ R) (x : ι → ℝ) :
    ‖clip R hR x‖ ≤ R := by
  apply (pi_norm_le_iff_of_nonneg hR).mpr
  intro i
  rw [Real.norm_eq_abs, abs_le]
  exact (projIcc (-R) R (by linarith) (x i)).property

theorem clip_eq_self {ι : Type*} [Fintype ι] (R : ℝ) (hR : 0 ≤ R) (x : ι → ℝ)
    (hx : ‖x‖ ≤ R) : clip R hR x = x := by
  ext i
  have hi : |x i| ≤ R := (norm_le_pi_norm x i).trans hx
  simp only [clip, projIcc_of_mem _ (abs_le.mp hi)]

/-- A bounded continuous family of linear operators has a solution on any
compact time interval. Coordinate clipping constructs a globally bounded
vector field; Gronwall proves the selected solution never reaches its
clipping region. This is a linear ODE theorem, not PDE local existence. -/
theorem exists_solution {ι : Type*} [Fintype ι] {T : ℝ} {K : ℝ≥0}
    (hT : 0 ≤ T) (A : ℝ → (ι → ℝ) →L[ℝ] (ι → ℝ))
    (hc : ContinuousOn A (Icc 0 T)) (hK : ∀ s ∈ Icc 0 T, ‖A s‖ ≤ (K : ℝ))
    (x₀ : ι → ℝ) :
    ∃ γ : ℝ → (ι → ℝ), γ 0 = x₀ ∧ ContinuousOn γ (Icc 0 T) ∧
      (∀ s ∈ Icc 0 T, HasDerivWithinAt γ (A s (γ s)) (Icc 0 T) s) ∧
      (∀ s ∈ Icc 0 T, ‖γ s‖ ≤ ‖x₀‖ * Real.exp ((K : ℝ) * s)) := by
  let R : ℝ := ‖x₀‖ * Real.exp ((K : ℝ) * T) + 1
  have hR : 0 ≤ R := by dsimp [R]; positivity
  let v : ℝ → (ι → ℝ) → (ι → ℝ) := fun s x => A s (clip R hR x)
  let U : ℝ≥0 := K * Real.toNNReal R
  have hv (s : ℝ) (hs : s ∈ Icc 0 T) : LipschitzWith K (v s) := by
    simpa only [v, Function.comp_def, mul_one] using!
      ((A s).lipschitzWith_of_opNorm_le (hK s hs)).comp (clip_lipschitz R hR)
  have hb (s : ℝ) (hs : s ∈ Icc 0 T) (x : ι → ℝ) : ‖v s x‖ ≤ (U : ℝ) := by
    calc
      _ ≤ ‖A s‖ * ‖clip R hR x‖ := (A s).le_opNorm _
      _ ≤ (K : ℝ) * R := mul_le_mul (hK s hs) (clip_bound R hR x) (norm_nonneg _) K.coe_nonneg
      _ = _ := by simp only [U, NNReal.coe_mul, Real.coe_toNNReal _ hR]
  have hpl : IsPicardLindelof v ⟨0, le_rfl, hT⟩ x₀ (U * Real.toNNReal T) 0 U K := by
    constructor
    · intro s hs
      exact (hv s hs).lipschitzOnWith
    · intro x _
      exact hc.clm_apply continuousOn_const
    · intro s hs x _
      exact hb s hs x
    · simp only [NNReal.coe_mul, Real.coe_toNNReal _ hT, NNReal.coe_zero, sub_zero, abs_zero,
        abs_of_nonneg hT, max_eq_left hT]
      exact le_rfl
  obtain ⟨γ, hγ0, hγd⟩ := hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have hγc : ContinuousOn γ (Icc 0 T) := fun s hs => (hγd s hs).continuousWithinAt
  have hr (s : ℝ) (hs : s ∈ Ico 0 T) : HasDerivWithinAt γ (v s (γ s)) (Ici s) s := by
    apply (hγd s ⟨hs.1, hs.2.le⟩).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hs.2)] with r hr hrt
    exact ⟨hs.1.trans hr, hrt.le⟩
  have hnorm (s : ℝ) (hs : s ∈ Icc 0 T) : ‖γ s‖ ≤ ‖x₀‖ * Real.exp ((K : ℝ) * s) := by
    have he := norm_le_gronwallBound_of_norm_deriv_right_le hγc hr
      (by rw [hγ0]) (fun r hr => show ‖v r (γ r)‖ ≤ (K : ℝ) * ‖γ r‖ + 0 from by
        dsimp only [v]
        exact ((A r).le_opNorm _).trans (by
          rw [add_zero]
          exact mul_le_mul (hK r ⟨hr.1, hr.2.le⟩) (clip_norm_le R hR (γ r)) (norm_nonneg _) K.coe_nonneg)) s hs
    simpa only [gronwallBound_ε0, sub_zero] using he
  have heq (s : ℝ) (hs : s ∈ Icc 0 T) : clip R hR (γ s) = γ s := by
    apply clip_eq_self R hR
    have he := mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 K.coe_nonneg)) (norm_nonneg x₀)
    exact (hnorm s hs).trans (he.trans (by dsimp only [R]; linarith))
  exact ⟨γ, hγ0, hγc, (fun s hs => by simpa only [v, heq s hs] using hγd s hs), hnorm⟩

end EAS.LinearPiODE

#print axioms EAS.LinearPiODE.exists_solution
