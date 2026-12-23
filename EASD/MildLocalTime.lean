import EASD.MildFixedPoint
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace EAS.Mild
noncomputable section
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [CompleteSpace X]
variable {T ε B : ℝ}

namespace Kernel
variable (K : Kernel X ε B) (hT : 0 ≤ T)

def Solves (f u : Path X T) : Prop :=
  ∀ t : Icc (0:ℝ) T, u t = f t + ∫ s in (0:ℝ)..t.val,
    K.op (t.val-s) (u (projIcc 0 T hT s)) (u (projIcc 0 T hT s))

theorem solves_iff (f u : Path X T) :
    K.Solves hT f u ↔ K.step hT f u = u := by
  constructor
  · intro h
    ext t
    rw [step,ContinuousMap.add_apply,K.duhamel_eq]
    exact (h t).symm
  · intro h t
    have hh := congrArg (fun w : Path X T => w t) h.symm
    change u t = f t + K.duhamel hT u u t at hh
    rwa [K.duhamel_eq] at hh

omit [CompleteSpace X] in
theorem initial {f u : Path X T} (hu : K.Solves hT f u) :
    u ⟨0,le_rfl,hT⟩ = f ⟨0,le_rfl,hT⟩ := by
  simpa using hu ⟨0,le_rfl,hT⟩

theorem stable {R : ℝ} (hs : B * (T + 2 * Real.sqrt (T/ε)) * R ≤ 1/4)
    {f g u v : Path X T} (hu : K.Solves hT f u) (hv : K.Solves hT g v)
    (hu' : ‖u‖ ≤ R) (hv' : ‖v‖ ≤ R) : ‖u - v‖ ≤ 2 * ‖f - g‖ := by
  have he := (K.solves_iff hT f u).mp hu
  have he' := (K.solves_iff hT g v).mp hv
  have ha := K.step_contract hT f hs hu' hv'
  rw [he] at ha
  have hb : K.step hT f v - v = f-g := by
    conv_lhs => rhs; rw [← he']
    unfold step
    abel
  have hh := norm_sub_le_norm_sub_add_norm_sub u (K.step hT f v) v
  rw [hb] at hh
  linarith

omit [CompleteSpace X] in
include K in
theorem local_time {A : ℝ} (ha : 0 ≤ A) :
    ∃ T : ℝ, 0 < T ∧ B * (T + 2 * Real.sqrt (T/ε)) * (2*A) ≤ 1/4 := by
  obtain ⟨t,ht,hh⟩ := HeatTimeFactor.exists_contraction_time (C := 8*B*A) K.viscosity
  refine ⟨t,ht,?_⟩
  nlinarith only [hh,mul_nonneg (mul_nonneg K.coefficient ha) ht.le]

/-- A single positive restart time works for every free trajectory
with the same bound, for fixed viscosity. -/
theorem local_solution {A : ℝ} (ha : 0 ≤ A) :
    ∃ T : ℝ, ∃ ht : 0 < T, ∀ f : Path X T, ‖f‖ ≤ A →
      ∃! u : Path X T, ‖u‖ ≤ 2*A ∧ K.Solves ht.le f u := by
  obtain ⟨t,ht,hh⟩ := K.local_time ha
  refine ⟨t,ht,fun f hf => ?_⟩
  simp only [K.solves_iff]
  exact K.fixed_point ht.le (by positivity) f (by linarith) hh
end Kernel

end
end EAS.Mild
#print axioms EAS.Mild.Kernel.solves_iff
#print axioms EAS.Mild.Kernel.initial
#print axioms EAS.Mild.Kernel.stable
#print axioms EAS.Mild.Kernel.local_time
#print axioms EAS.Mild.Kernel.local_solution