import EASD.VectorTransportIdentity

open MeasureTheory SobolevSpace
open scoped ENNReal

namespace EAS.HomogeneousInterpolation
noncomputable section

/-- The actual smooth vector transport commutator has the manuscript's
asymmetric gradient/top-order bound. Finite coordinates and directions are
summed with constants depending only on n,k. -/
theorem vector_transport_commutator_bound {n : ℕ} [NeZero n] {k : ℕ} (hk : 0 < k) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ (U V : EAS.MixedSobolev.VelocitySpace n (k + 1) (Point n))
        (AF AG BU BV : ℝ), 0 ≤ AF → 0 ≤ AG → 0 ≤ BU → 0 ≤ BV →
      (∀ a : Fin (k + 1) → Fin n, ‖U.val.2 a‖ ≤ BU) →
      (∀ a : Fin (k + 1) → Fin n, ‖V.val.2 a‖ ≤ BV) →
      ∀ (u v : Point n → Point n), ContDiff ℝ (⊤ : ℕ∞) u → ContDiff ℝ (⊤ : ℕ∞) v →
      (U.val.1 : Point n → Point n) =ᵐ[volume] u → (V.val.1 : Point n → Point n) =ᵐ[volume] v →
      ∀ GU GV : Fin n → Fin n → Lp ℝ ∞ (volume : Measure (Point n)),
      (∀ l i, (GU l i : Point n → ℝ) =ᵐ[volume] PDE.partialDeriv i (fun x => u x l)) →
      (∀ l i, (GV l i : Point n → ℝ) =ᵐ[volume] PDE.partialDeriv i (fun x => v x l)) →
      (∀ l i, ‖GU l i‖ ≤ AF) → (∀ l i, ‖GV l i‖ ≤ AG) →
      ∀ (α : List (Fin n)), α.length = k + 1 →
      MemLp (fun x => PDE.iteratedPartialDeriv α (vectorAdvection u v) x -
        vectorAdvection u (PDE.iteratedPartialDeriv α v) x) 2 volume ∧
      lpNorm (fun x => PDE.iteratedPartialDeriv α (vectorAdvection u v) x -
        vectorAdvection u (PDE.iteratedPartialDeriv α v) x) 2 volume ≤
          C * (AF * BV + AG * BU) := by
  obtain ⟨K, hK, hscalar⟩ := smooth_transport_commutator_bound (n := n) hk
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := one_le_pow₀ hn
  refine ⟨(n : ℝ) ^ 2 * K, ?_, fun U V AF AG BU BV hAF hAG hBU hBV hU hV
    u v hu hv hUu hVv GU GV hGU hGV hGUn hGVn α hα => ?_⟩
  · nlinarith [mul_nonneg (sub_nonneg.mpr hn2) (sub_nonneg.mpr hK)]
  let S (i : Fin n) := EAS.MixedSobolev.mapHomogeneous (EuclideanSpace.proj i) U
  let T (l : Fin n) := EAS.MixedSobolev.mapHomogeneous (EuclideanSpace.proj l) V
  have hS (i : Fin n) (a : Fin (k + 1) → Fin n) : ‖(S i).val.2 a‖ ≤ BU :=
    ((EAS.MixedSobolev.mapHomogeneous_top_norm (EuclideanSpace.proj i) U a).trans
      (mul_le_of_le_one_left (norm_nonneg _) (euclidean_projection_norm_le_one i))).trans (hU a)
  have hT (l : Fin n) (a : Fin (k + 1) → Fin n) : ‖(T l).val.2 a‖ ≤ BV :=
    ((EAS.MixedSobolev.mapHomogeneous_top_norm (EuclideanSpace.proj l) V a).trans
      (mul_le_of_le_one_left (norm_nonneg _) (euclidean_projection_norm_le_one l))).trans (hV a)
  have hSb (i : Fin n) : ((S i).val.1 : Point n → ℝ) =ᵐ[volume] fun x => u x i := by
    filter_upwards [(EuclideanSpace.proj i : Point n →L[ℝ] ℝ).coeFn_compLp U.val.1, hUu]
      with x hx hy
    change (EuclideanSpace.proj i : Point n →L[ℝ] ℝ).compLp U.val.1 x = _
    rw [hx, hy]
    rfl
  have hTb (l : Fin n) : ((T l).val.1 : Point n → ℝ) =ᵐ[volume] fun x => v x l := by
    filter_upwards [(EuclideanSpace.proj l : Point n →L[ℝ] ℝ).coeFn_compLp V.val.1, hVv]
      with x hx hy
    change (EuclideanSpace.proj l : Point n →L[ℝ] ℝ).compLp V.val.1 x = _
    rw [hx, hy]
    rfl
  let F (i l : Fin n) : Point n → ℝ := fun x =>
    PDE.iteratedPartialDeriv α (fun y => u y i * PDE.partialDeriv i (fun z => v z l) y) x -
      u x i * PDE.partialDeriv i (PDE.iteratedPartialDeriv α (fun y => v y l)) x
  have hF (i l : Fin n) : MemLp (F i l) 2 volume ∧
      lpNorm (F i l) 2 volume ≤ K * (AF * BV + AG * BU) := by
    apply hscalar (S i) (T l) AF AG BU BV hAF hAG hBU hBV (hS i) (hT l)
      (fun x => u x i) (fun x => v x l)
      ((EuclideanSpace.proj i : Point n →L[ℝ] ℝ).contDiff.comp hu)
      ((EuclideanSpace.proj l : Point n →L[ℝ] ℝ).contDiff.comp hv)
      (hSb i) (hTb l) (GU i) (GV l) (hGU i) (hGV l) (hGUn i) (hGVn l) α hα i
  let Q : Point n → Point n := fun x => PDE.iteratedPartialDeriv α (vectorAdvection u v) x -
    vectorAdvection u (PDE.iteratedPartialDeriv α v) x
  have hcoord (l : Fin n) : MemLp (fun x => Q x l) 2 volume ∧
      lpNorm (fun x => Q x l) 2 volume ≤ n * (K * (AF * BV + AG * BU)) := by
    have he : (fun x => Q x l) = fun x => ∑ i : Fin n, F i l x :=
      funext (vector_transport_commutator_coordinate u v hu hv α l)
    rw [he]
    have hm : MemLp (fun x => ∑ i : Fin n, F i l x) 2 volume := by
      simpa only [Finset.sum_fn] using memLp_finsetSum Finset.univ (fun i _ => (hF i l).1)
    refine ⟨hm, ?_⟩
    calc
      _ ≤ ∑ i : Fin n, lpNorm (F i l) 2 volume := by
        simpa only [Finset.sum_fn] using lpNorm_sum_le (fun i (_ : i ∈ Finset.univ) => (hF i l).1) (by norm_num)
      _ ≤ ∑ _i : Fin n, K * (AF * BV + AG * BU) := Finset.sum_le_sum (fun i _ => (hF i l).2)
      _ = _ := by simp
  refine ⟨memLp_piLp_iff.mpr (fun l => (hcoord l).1), ?_⟩
  calc
    _ ≤ ∑ l : Fin n, lpNorm (fun x => Q x l) 2 volume :=
      lpNorm_piLp_le_sum Q (fun l => (hcoord l).1)
    _ ≤ ∑ _l : Fin n, n * (K * (AF * BV + AG * BU)) := Finset.sum_le_sum (fun l _ => (hcoord l).2)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- The nonlinear self-transport commutator is controlled by the gradient
bound times the quadratic top-word energy, with no L2 velocity norm. -/
theorem vector_self_transport_commutator_bound {n : ℕ} [NeZero n] {k : ℕ} (hk : 0 < k) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ (U : EAS.MixedSobolev.VelocitySpace n (k + 1) (Point n)) (A : ℝ), 0 ≤ A →
      ∀ (u : Point n → Point n), ContDiff ℝ (⊤ : ℕ∞) u →
      (U.val.1 : Point n → Point n) =ᵐ[volume] u →
      ∀ G : Fin n → Fin n → Lp ℝ ∞ (volume : Measure (Point n)),
      (∀ l i, (G l i : Point n → ℝ) =ᵐ[volume] PDE.partialDeriv i (fun x => u x l)) →
      (∀ l i, ‖G l i‖ ≤ A) →
      ∀ (α : List (Fin n)), α.length = k + 1 →
      MemLp (fun x => PDE.iteratedPartialDeriv α (vectorAdvection u u) x -
        vectorAdvection u (PDE.iteratedPartialDeriv α u) x) 2 volume ∧
      lpNorm (fun x => PDE.iteratedPartialDeriv α (vectorAdvection u u) x -
        vectorAdvection u (PDE.iteratedPartialDeriv α u) x) 2 volume ≤
          C * A * EAS.MixedSobolev.topWordEnergy U := by
  obtain ⟨C, hC, hbound⟩ := vector_transport_commutator_bound (n := n) hk
  refine ⟨2 * C, by linarith, fun U A hA u hu hU G hG hGn α hα => ?_⟩
  have hB : 0 ≤ EAS.MixedSobolev.topWordEnergy U := Real.sqrt_nonneg _
  have htop := topWordEnergy_coordinate_bound U
  obtain ⟨hm, hn⟩ := hbound U U A A (EAS.MixedSobolev.topWordEnergy U)
    (EAS.MixedSobolev.topWordEnergy U) hA hA hB hB htop htop
    u u hu hu hU hU G G hG hG hGn hGn α hα
  refine ⟨hm, hn.trans_eq ?_⟩
  ring

/-- The sum over all ordered top derivative words obeys the same nonlinear
energy estimate. Repeated multiindices are retained explicitly in this norm
convention; its comparison with the paper's unordered convention is finite. -/
theorem vector_self_transport_commutator_sum {n : ℕ} [NeZero n] {k : ℕ} (hk : 0 < k) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (U : EAS.MixedSobolev.VelocitySpace n (k + 1) (Point n)) (A : ℝ), 0 ≤ A →
      ∀ (u : Point n → Point n), ContDiff ℝ (⊤ : ℕ∞) u →
      (U.val.1 : Point n → Point n) =ᵐ[volume] u →
      ∀ G : Fin n → Fin n → Lp ℝ ∞ (volume : Measure (Point n)),
      (∀ l i, (G l i : Point n → ℝ) =ᵐ[volume] PDE.partialDeriv i (fun x => u x l)) →
      (∀ l i, ‖G l i‖ ≤ A) →
      ∑ a : Fin (k + 1) → Fin n,
        lpNorm (fun x => PDE.iteratedPartialDeriv (List.ofFn a) (vectorAdvection u u) x -
          vectorAdvection u (PDE.iteratedPartialDeriv (List.ofFn a) u) x) 2 volume ≤
          C * A * EAS.MixedSobolev.topWordEnergy U := by
  obtain ⟨C, hC, hbound⟩ := vector_self_transport_commutator_bound (n := n) hk
  refine ⟨(Fintype.card (Fin (k + 1) → Fin n) : ℝ) * C, by positivity,
    fun U A hA u hu hU G hG hGn => ?_⟩
  calc
    _ ≤ ∑ _a : Fin (k + 1) → Fin n, C * A * EAS.MixedSobolev.topWordEnergy U :=
      Finset.sum_le_sum (fun a _ => (hbound U A hA u hu hU G hG hGn (List.ofFn a) (by simp)).2)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

end
end EAS.HomogeneousInterpolation

#print axioms EAS.HomogeneousInterpolation.vector_transport_commutator_bound

#print axioms EAS.HomogeneousInterpolation.vector_self_transport_commutator_bound
#print axioms EAS.HomogeneousInterpolation.vector_self_transport_commutator_sum
