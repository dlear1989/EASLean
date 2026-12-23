import EASD.SmoothHomogeneousProduct

open SobolevSpace

namespace EAS.HomogeneousInterpolation
noncomputable section

/-- The nonzero-first-factor terms of the ordered transport Leibniz expansion. -/
def transportSplits {n : ℕ} : List (Fin n) → List (List (Fin n) × List (Fin n))
  | [] => []
  | i :: α =>
      (transportSplits α).map (fun q => (q.1, i :: q.2)) ++
        (derivativeSplits α).map (fun q => (i :: q.1, q.2))

/-- Exactly the zero-order coefficient term cancels in the transport commutator. -/
theorem derivativeSplits_eq_transport {n : ℕ} (α : List (Fin n)) :
    derivativeSplits α = ([], α) :: transportSplits α := by
  induction α with
  | nil => rfl
  | cons i α ih => simp only [derivativeSplits, transportSplits, ih, List.map_cons, List.cons_append]

theorem transportSplits_first_positive {n : ℕ} {α : List (Fin n)}
    {q : List (Fin n) × List (Fin n)} (hq : q ∈ transportSplits α) : 0 < q.1.length := by
  induction α generalizing q with
  | nil => simp only [transportSplits, List.not_mem_nil] at hq
  | cons i α ih =>
    simp only [transportSplits, List.mem_append, List.mem_map] at hq
    rcases hq with ⟨r, hr, rfl⟩ | ⟨r, _, rfl⟩
    · exact ih (q := r) hr
    · simp

theorem transportSplits_length {n : ℕ} {α : List (Fin n)}
    {q : List (Fin n) × List (Fin n)} (hq : q ∈ transportSplits α) :
    q.1.length + q.2.length = α.length := by
  apply derivativeSplits_length
  rw [derivativeSplits_eq_transport]
  exact List.mem_cons_of_mem _ hq

theorem transportSplits_card_le {n : ℕ} (α : List (Fin n)) :
    (transportSplits α).length ≤ 2 ^ α.length := by
  have h := congrArg List.length (derivativeSplits_eq_transport α)
  rw [length_derivativeSplits, List.length_cons] at h
  omega

/-- Classical transport commutator identity. The omitted leading term is
cancelled algebraically, with no division by a possibly vanishing velocity. -/
theorem smooth_transport_commutator_expansion {n : ℕ} (α : List (Fin n))
    (i : Fin n) (f g : Point n → ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g) (x : Point n) :
    PDE.iteratedPartialDeriv α (fun y => f y * PDE.partialDeriv i g y) x -
      f x * PDE.partialDeriv i (PDE.iteratedPartialDeriv α g) x =
        ((transportSplits α).map (fun q => PDE.iteratedPartialDeriv q.1 f x *
          PDE.iteratedPartialDeriv q.2 (PDE.partialDeriv i g) x)).sum := by
  have hgi : ContDiff ℝ (⊤ : ℕ∞) (PDE.partialDeriv i g) :=
    PDE.contDiff_top_iteratedPartialDeriv hg [i]
  have hcomm : PDE.iteratedPartialDeriv α (PDE.partialDeriv i g) x =
      PDE.partialDeriv i (PDE.iteratedPartialDeriv α g) x := by
    rw [← PDE.iteratedPartialDeriv_append_single α i g x]
    have hp : (α ++ [i]).Perm ([i] ++ α) := List.perm_append_comm
    simpa only [List.singleton_append, PDE.iteratedPartialDeriv] using
      congrFun (iteratedPartialDeriv_congr_perm_smooth hg hp) x
  rw [iteratedPartialDeriv_mul_eq_sum_split α f (PDE.partialDeriv i g) hf hgi x,
    derivativeSplits_eq_transport, List.map_cons, List.sum_cons]
  change f x * PDE.iteratedPartialDeriv α (PDE.partialDeriv i g) x + _ - _ = _
  rw [hcomm]
  ring

end
end EAS.HomogeneousInterpolation

#print axioms EAS.HomogeneousInterpolation.derivativeSplits_eq_transport
#print axioms EAS.HomogeneousInterpolation.transportSplits_first_positive
#print axioms EAS.HomogeneousInterpolation.transportSplits_length
#print axioms EAS.HomogeneousInterpolation.transportSplits_card_le
#print axioms EAS.HomogeneousInterpolation.smooth_transport_commutator_expansion
