import EASD.WeakTransportIdentity
import EASD.VectorHomogeneousInterpolation

open MeasureTheory SobolevSpace
open scoped ENNReal

namespace EAS.HomogeneousInterpolation
noncomputable section

/-- The l-th component of the weak vector commutator, summed over transport directions. -/
def vectorWeakTransportComponent {n k : ℕ} [NeZero n] (hk0 : 0 < k)
    (hk : (n : ℝ) < 2 * k) (a : Fin (k + 1) → Fin n)
    (U V : EAS.MixedSobolev.VelocitySpace n (k + 1) (Point n)) (l : Fin n) :
    Lp ℝ 2 (volume : Measure (Point n)) :=
  ∑ j : Fin n, weakTransportRemainder hk0 hk a j
    (EAS.MixedSobolev.mapHomogeneous (EuclideanSpace.proj j) U)
    (EAS.MixedSobolev.mapHomogeneous (EuclideanSpace.proj l) V)

/-- The complete weak vector commutator is an actual vector-valued L2 class. -/
def vectorWeakTransportRemainder {n k : ℕ} [NeZero n] (hk0 : 0 < k)
    (hk : (n : ℝ) < 2 * k) (a : Fin (k + 1) → Fin n)
    (U V : EAS.MixedSobolev.VelocitySpace n (k + 1) (Point n)) :
    Lp (Point n) 2 (volume : Measure (Point n)) :=
  (show MemLp (fun x => WithLp.toLp 2 (fun l : Fin n => vectorWeakTransportComponent hk0 hk a U V l x)) 2 volume from
    memLp_piLp_iff.mpr (fun l => Lp.memLp (vectorWeakTransportComponent hk0 hk a U V l))).toLp
      (fun x => WithLp.toLp 2 (fun l : Fin n => vectorWeakTransportComponent hk0 hk a U V l x))

theorem vectorWeakTransportRemainder_ae {n k : ℕ} [NeZero n] (hk0 : 0 < k)
    (hk : (n : ℝ) < 2 * k) (a : Fin (k + 1) → Fin n)
    (U V : EAS.MixedSobolev.VelocitySpace n (k + 1) (Point n)) :
    (vectorWeakTransportRemainder hk0 hk a U V : Point n → Point n) =ᵐ[volume]
      fun x => WithLp.toLp 2 (fun l : Fin n => vectorWeakTransportComponent hk0 hk a U V l x) := by
  unfold vectorWeakTransportRemainder
  exact MemLp.coeFn_toLp _

/-- Coordinate projection retains the entire scalar directional sum. -/
theorem vectorWeakTransportRemainder_coordinate {n k : ℕ} [NeZero n] (hk0 : 0 < k)
    (hk : (n : ℝ) < 2 * k) (a : Fin (k + 1) → Fin n)
    (U V : EAS.MixedSobolev.VelocitySpace n (k + 1) (Point n)) (l : Fin n) :
    (EuclideanSpace.proj l : Point n →L[ℝ] ℝ).compLp (vectorWeakTransportRemainder hk0 hk a U V) =
      vectorWeakTransportComponent hk0 hk a U V l := by
  apply Lp.ext
  filter_upwards [(EuclideanSpace.proj l : Point n →L[ℝ] ℝ).coeFn_compLp
    (vectorWeakTransportRemainder hk0 hk a U V), vectorWeakTransportRemainder_ae hk0 hk a U V] with x hx hy
  rw [hx, hy]
  rfl

/-- Complete vector distributional commutator identity, componentwise against
all compact smooth tests, for the original weak homogeneous data. -/
theorem vectorWeakTransportRemainder_test {n k : ℕ} [NeZero n] (hk0 : 0 < k)
    (hk : (n : ℝ) < 2 * k) (a : Fin (k + 1) → Fin n)
    (U V : EAS.MixedSobolev.VelocitySpace n (k + 1) (Point n)) (l : Fin n)
    (φ : EAS.MixedSobolev.Test n) :
    EAS.MixedSobolev.testPairing 2 φ
      ((EuclideanSpace.proj l : Point n →L[ℝ] ℝ).compLp (vectorWeakTransportRemainder hk0 hk a U V)) =
      ∑ j : Fin n, weakTransportTestCLM hk a j φ
        (EAS.MixedSobolev.mapHomogeneous (EuclideanSpace.proj j) U)
        (EAS.MixedSobolev.mapHomogeneous (EuclideanSpace.proj l) V) := by
  rw [vectorWeakTransportRemainder_coordinate]
  change EAS.MixedSobolev.testPairing 2 φ (∑ j : Fin n, weakTransportRemainder hk0 hk a j
    (EAS.MixedSobolev.mapHomogeneous (EuclideanSpace.proj j) U)
    (EAS.MixedSobolev.mapHomogeneous (EuclideanSpace.proj l) V)) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact weakTransportRemainder_test hk0 hk a j _ _ φ

/-- The full weak vector commutator satisfies the tame gradient/top-order bound. -/
theorem vectorWeakTransportRemainder_bound {n k : ℕ} [NeZero n] (hk0 : 0 < k)
    (hk : (n : ℝ) < 2 * k) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ (U V : EAS.MixedSobolev.VelocitySpace n (k + 1) (Point n)) (AU AV BU BV : ℝ),
      0 ≤ AU → 0 ≤ AV → 0 ≤ BU → 0 ≤ BV →
      (∀ a : Fin (k + 1) → Fin n, ‖U.val.2 a‖ ≤ BU) →
      (∀ a : Fin (k + 1) → Fin n, ‖V.val.2 a‖ ≤ BV) →
      (∀ i b : Fin n, ‖homogeneousGradientBaseCLM hk b
        (EAS.MixedSobolev.mapHomogeneous (EuclideanSpace.proj i) U)‖ ≤ AU) →
      (∀ l j : Fin n, ‖homogeneousGradientBaseCLM hk j
        (EAS.MixedSobolev.mapHomogeneous (EuclideanSpace.proj l) V)‖ ≤ AV) →
      ∀ a : Fin (k + 1) → Fin n,
      ‖vectorWeakTransportRemainder hk0 hk a U V‖ ≤ C * (AU * BV + AV * BU) := by
  obtain ⟨K, hK, hbound⟩ := weakTransportRemainder_bound hk0 hk
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := one_le_pow₀ hn
  refine ⟨(n : ℝ) ^ 2 * K, ?_, fun U V AU AV BU BV hAU hAV hBU hBV hU hV hGU hGV a => ?_⟩
  · nlinarith [mul_nonneg (sub_nonneg.mpr hn2) (sub_nonneg.mpr hK)]
  let S (i : Fin n) := EAS.MixedSobolev.mapHomogeneous (EuclideanSpace.proj i) U
  let T (l : Fin n) := EAS.MixedSobolev.mapHomogeneous (EuclideanSpace.proj l) V
  have hS (i : Fin n) (b : Fin (k + 1) → Fin n) : ‖(S i).val.2 b‖ ≤ BU :=
    ((EAS.MixedSobolev.mapHomogeneous_top_norm (EuclideanSpace.proj i) U b).trans
      (mul_le_of_le_one_left (norm_nonneg _) (euclidean_projection_norm_le_one i))).trans (hU b)
  have hT (l : Fin n) (b : Fin (k + 1) → Fin n) : ‖(T l).val.2 b‖ ≤ BV :=
    ((EAS.MixedSobolev.mapHomogeneous_top_norm (EuclideanSpace.proj l) V b).trans
      (mul_le_of_le_one_left (norm_nonneg _) (euclidean_projection_norm_le_one l))).trans (hV b)
  have hscalar (j l : Fin n) :
      ‖weakTransportRemainder hk0 hk a j (S j) (T l)‖ ≤ K * (AU * BV + AV * BU) :=
    hbound (S j) (T l) AU AV BU BV hAU hAV hBU hBV (hS j) (hT l) (hGU j) a j (hGV l j)
  have hcomponent (l : Fin n) : ‖vectorWeakTransportComponent hk0 hk a U V l‖ ≤
      n * (K * (AU * BV + AV * BU)) := by
    calc
      _ ≤ ∑ j : Fin n, ‖weakTransportRemainder hk0 hk a j (S j) (T l)‖ := norm_sum_le _ _
      _ ≤ ∑ _j : Fin n, K * (AU * BV + AV * BU) := Finset.sum_le_sum (fun j _ => hscalar j l)
      _ = _ := by simp
  let F : Point n → Point n := fun x => WithLp.toLp 2
    (fun l : Fin n => vectorWeakTransportComponent hk0 hk a U V l x)
  have he : ‖vectorWeakTransportRemainder hk0 hk a U V‖ = lpNorm F 2 volume := by
    change (eLpNorm _ 2 volume).toReal = (eLpNorm F 2 volume).toReal
    rw [eLpNorm_congr_ae (vectorWeakTransportRemainder_ae hk0 hk a U V)]
  rw [he]
  calc
    _ ≤ ∑ l : Fin n, lpNorm (fun x => vectorWeakTransportComponent hk0 hk a U V l x) 2 volume :=
      lpNorm_piLp_le_sum F (fun l => Lp.memLp (vectorWeakTransportComponent hk0 hk a U V l))
    _ = ∑ l : Fin n, ‖vectorWeakTransportComponent hk0 hk a U V l‖ :=
      Finset.sum_congr rfl (fun _ _ => rfl)
    _ ≤ ∑ _l : Fin n, n * (K * (AU * BV + AV * BU)) := Finset.sum_le_sum (fun l _ => hcomponent l)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

end
end EAS.HomogeneousInterpolation

#print axioms EAS.HomogeneousInterpolation.vectorWeakTransportRemainder
#print axioms EAS.HomogeneousInterpolation.vectorWeakTransportRemainder_coordinate
#print axioms EAS.HomogeneousInterpolation.vectorWeakTransportRemainder_test

#print axioms EAS.HomogeneousInterpolation.vectorWeakTransportRemainder_bound
