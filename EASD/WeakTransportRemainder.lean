import EASD.WeakTransportTerms
import EASD.TransportSplits

open MeasureTheory SobolevSpace SobolevSpace.Approximation Filter
open scoped ENNReal Topology

namespace EAS.HomogeneousInterpolation
noncomputable section

/-- The nonzero-first-factor transport split, based at its first gradient. -/
def weakTransportSplitCLM {n k : ℕ} [NeZero n] (hk0 : 0 < k)
    (hk : (n : ℝ) < 2 * k) (j : Fin n) (q : List (Fin n) × List (Fin n)) :
    EAS.MixedSobolev.VelocitySpace n (k + 1) ℝ →L[ℝ]
      EAS.MixedSobolev.VelocitySpace n (k + 1) ℝ →L[ℝ] Lp ℝ 2 (volume : Measure (Point n)) :=
  match q.1 with
  | [] => 0
  | i :: β => weakTransportTermCLM hk0 hk i j β q.2

/-- The complete scalar directional weak commutator remainder as an L2 class. -/
def weakTransportRemainder {n k : ℕ} [NeZero n] (hk0 : 0 < k)
    (hk : (n : ℝ) < 2 * k) (a : Fin (k + 1) → Fin n) (j : Fin n)
    (U V : EAS.MixedSobolev.VelocitySpace n (k + 1) ℝ) :
    Lp ℝ 2 (volume : Measure (Point n)) :=
  ((transportSplits (List.ofFn a)).map (fun q => weakTransportSplitCLM hk0 hk j q U V)).sum

/-- Mixed smooth coordinate derivatives commute with taking a first gradient. -/
theorem smooth_gradient_word_eq {n : ℕ} (f : Point n → ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (i : Fin n) (β : List (Fin n)) :
    PDE.iteratedPartialDeriv β (PDE.partialDeriv i f) = PDE.iteratedPartialDeriv (i :: β) f := by
  funext x
  rw [← PDE.iteratedPartialDeriv_append_single β i f x]
  have hp : (β ++ [i]).Perm ([i] ++ β) := List.perm_append_comm
  simpa only [List.singleton_append] using congrFun (iteratedPartialDeriv_congr_perm_smooth hf hp) x

theorem weakTransportRemainder_continuous {n k : ℕ} [NeZero n] (hk0 : 0 < k)
    (hk : (n : ℝ) < 2 * k) (a : Fin (k + 1) → Fin n) (j : Fin n) :
    Continuous (fun p : EAS.MixedSobolev.VelocitySpace n (k + 1) ℝ ×
      EAS.MixedSobolev.VelocitySpace n (k + 1) ℝ => weakTransportRemainder hk0 hk a j p.1 p.2) := by
  have hterm (q : List (Fin n) × List (Fin n)) :
      Continuous (fun p : EAS.MixedSobolev.VelocitySpace n (k + 1) ℝ ×
        EAS.MixedSobolev.VelocitySpace n (k + 1) ℝ => weakTransportSplitCLM hk0 hk j q p.1 p.2) := by
    rcases q with ⟨β, γ⟩
    cases β with
    | nil => exact continuous_const
    | cons i β =>
      change Continuous (fun p : EAS.MixedSobolev.VelocitySpace n (k + 1) ℝ ×
          EAS.MixedSobolev.VelocitySpace n (k + 1) ℝ =>
        homogeneousLeibnizTermCLM hk0 β γ (homogeneousGradientCLM hk i p.1) (homogeneousGradientCLM hk j p.2))
      exact (homogeneousLeibnizTermCLM_continuous hk0 β γ).comp
        (((homogeneousGradientCLM hk i).continuous.comp continuous_fst).prodMk
          ((homogeneousGradientCLM hk j).continuous.comp continuous_snd))
  have hsum (L : List (List (Fin n) × List (Fin n))) :
      Continuous (fun p : EAS.MixedSobolev.VelocitySpace n (k + 1) ℝ ×
        EAS.MixedSobolev.VelocitySpace n (k + 1) ℝ =>
        (L.map (fun q => weakTransportSplitCLM hk0 hk j q p.1 p.2)).sum) := by
    induction L with
    | nil => exact continuous_const
    | cons q L ih =>
      simpa only [List.map_cons, List.sum_cons] using (hterm q).fun_add ih
  exact hsum _

/-- The complete weak remainder equals the actual classical commutator for
smooth representatives, including every ordered transport term. -/
theorem weakTransportRemainder_smooth_ae {n k : ℕ} [NeZero n] (hk0 : 0 < k)
    (hk : (n : ℝ) < 2 * k) (a : Fin (k + 1) → Fin n) (j : Fin n)
    (U V : EAS.MixedSobolev.VelocitySpace n (k + 1) ℝ) (f g : Point n → ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hU : (U.val.1 : Point n → ℝ) =ᵐ[volume] f) (hV : (V.val.1 : Point n → ℝ) =ᵐ[volume] g) :
    (weakTransportRemainder hk0 hk a j U V : Point n → ℝ) =ᵐ[volume] fun x =>
      PDE.iteratedPartialDeriv (List.ofFn a) (fun y => f y * PDE.partialDeriv j g y) x -
        f x * PDE.partialDeriv j (PDE.iteratedPartialDeriv (List.ofFn a) g) x := by
  have hterm (q) (hq : q ∈ transportSplits (List.ofFn a)) :
      (weakTransportSplitCLM hk0 hk j q U V : Point n → ℝ) =ᵐ[volume] fun x =>
        PDE.iteratedPartialDeriv q.1 f x * PDE.iteratedPartialDeriv q.2 (PDE.partialDeriv j g) x := by
    rcases q with ⟨β, γ⟩
    have hp := transportSplits_first_positive hq
    have hl := transportSplits_length hq
    cases β with
    | nil => simp at hp
    | cons i β =>
      have hs : β.length + γ.length = k := by simp only [List.length_cons, List.length_ofFn] at hl; omega
      have he := weakTransportTermCLM_smooth_ae hk0 hk i j β γ hs U V f g hf hg hU hV
      simpa only [weakTransportSplitCLM, smooth_gradient_word_eq f hf i β] using he
  have hsum := lp_list_sum_ae (transportSplits (List.ofFn a))
    (fun q => weakTransportSplitCLM hk0 hk j q U V)
    (fun q x => PDE.iteratedPartialDeriv q.1 f x * PDE.iteratedPartialDeriv q.2 (PDE.partialDeriv j g) x) hterm
  exact hsum.trans (Filter.EventuallyEq.of_eq
    (funext (smooth_transport_commutator_expansion (List.ofFn a) j f g hf hg)).symm)

set_option maxHeartbeats 800000 in
/-- Full L2 convergence of the assembled weak remainders under mollification. -/
theorem weakTransportRemainder_mollification_tendsto {n k : ℕ} [NeZero n] (hk0 : 0 < k)
    (hk : (n : ℝ) < 2 * k) (a : Fin (k + 1) → Fin n) (j : Fin n) (μ : Mollifier n)
    (U V : EAS.MixedSobolev.VelocitySpace n (k + 1) ℝ) :
    Tendsto (fun ε => weakTransportRemainder hk0 hk a j
      (EAS.MixedSobolev.mollifyVelocityReal μ ε U) (EAS.MixedSobolev.mollifyVelocityReal μ ε V))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (weakTransportRemainder hk0 hk a j U V)) := by
  have hK : (n : ℝ) < 2 * ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
  exact ((weakTransportRemainder_continuous hk0 hk a j).tendsto (U, V)).comp
    ((scalar_homogeneous_mollification_tendsto hK μ U).prodMk_nhds
      (scalar_homogeneous_mollification_tendsto hK μ V))

/-- The complete weak remainder obeys the gradient/top-order tame bound. -/
theorem weakTransportRemainder_bound {n k : ℕ} [NeZero n] (hk0 : 0 < k)
    (hk : (n : ℝ) < 2 * k) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ (U V : EAS.MixedSobolev.VelocitySpace n (k + 1) ℝ) (AU AV BU BV : ℝ),
      0 ≤ AU → 0 ≤ AV → 0 ≤ BU → 0 ≤ BV →
      (∀ a : Fin (k + 1) → Fin n, ‖U.val.2 a‖ ≤ BU) →
      (∀ a : Fin (k + 1) → Fin n, ‖V.val.2 a‖ ≤ BV) →
      (∀ i : Fin n, ‖homogeneousGradientBaseCLM hk i U‖ ≤ AU) →
      ∀ (a : Fin (k + 1) → Fin n) (j : Fin n), ‖homogeneousGradientBaseCLM hk j V‖ ≤ AV →
      ‖weakTransportRemainder hk0 hk a j U V‖ ≤ C * (AU * BV + AV * BU) := by
  obtain ⟨K, hK, hterm⟩ := weakTransportTermCLM_bound hk0 hk
  refine ⟨2 ^ (k + 1) * K, ?_, fun U V AU AV BU BV hAU hAV hBU hBV hU hV hGU a j hGV => ?_⟩
  · have hp : (1 : ℝ) ≤ 2 ^ (k + 1) := one_le_pow₀ (by norm_num)
    nlinarith [mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hK)]
  have ht (q) (hq : q ∈ transportSplits (List.ofFn a)) :
      ‖weakTransportSplitCLM hk0 hk j q U V‖ ≤ K * (AU * BV + AV * BU) := by
    rcases q with ⟨β, γ⟩
    have hp := transportSplits_first_positive hq
    have hl := transportSplits_length hq
    cases β with
    | nil => simp at hp
    | cons i β =>
      have hs : β.length + γ.length = k := by simp only [List.length_cons, List.length_ofFn] at hl; omega
      have he := hterm U V BU BV hBU hBV hU hV i j β γ hs
      apply he.trans
      gcongr
      exact hGU i
  have hs := norm_list_sum_bound (transportSplits (List.ofFn a))
    (fun q => weakTransportSplitCLM hk0 hk j q U V) (K * (AU * BV + AV * BU)) ht
  apply hs.trans
  have hM : 0 ≤ K * (AU * BV + AV * BU) :=
    mul_nonneg (by linarith) (add_nonneg (mul_nonneg hAU hBV) (mul_nonneg hAV hBU))
  calc
    _ ≤ (2 ^ (List.ofFn a).length : ℕ) * (K * (AU * BV + AV * BU)) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast transportSplits_card_le (List.ofFn a)) hM
    _ = _ := by rw [List.length_ofFn, Nat.cast_pow, Nat.cast_ofNat]; ring

end
end EAS.HomogeneousInterpolation

#print axioms EAS.HomogeneousInterpolation.weakTransportRemainder_continuous
#print axioms EAS.HomogeneousInterpolation.weakTransportRemainder_smooth_ae
#print axioms EAS.HomogeneousInterpolation.weakTransportRemainder_mollification_tendsto

#print axioms EAS.HomogeneousInterpolation.weakTransportRemainder_bound
