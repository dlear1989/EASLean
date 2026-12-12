import Mathlib

namespace EAS.OriginTransport

open scoped BigOperators

/-- An even real function differentiable at zero has derivative zero there. -/
theorem derivative_zero_of_even
    {f : ℝ → ℝ} {a : ℝ}
    (hd : HasDerivAt f a 0)
    (he : ∀ s, f (-s) = f s) :
    a = 0 := by
  have hn : HasDerivAt (fun s : ℝ => -s) (-1) 0 := by
    have h := (hasDerivAt_id (0 : ℝ)).neg
    change HasDerivAt (fun s : ℝ => -s) (-1 : ℝ) 0 at h
    exact h
  have hd' : HasDerivAt f a (-(0 : ℝ)) := by simpa using hd
  have hcomp : HasDerivAt (fun s : ℝ => f (-s)) (a * (-1)) 0 :=
    hd'.comp 0 hn
  have heq : (fun s : ℝ => f (-s)) = f := funext he
  rw [heq] at hcomp
  have hu := hd.unique hcomp
  linarith

/-- Product rule for a finite collection of velocity components vanishing
at the origin. Only the derivatives of the first factors survive. -/
theorem derivative_transport_sum
    {ι : Type*} (S : Finset ι)
    (U V : ι → ℝ → ℝ) (dU dV : ι → ℝ)
    (hU : ∀ k, HasDerivAt (U k) (dU k) 0)
    (hV : ∀ k, HasDerivAt (V k) (dV k) 0)
    (hzero : ∀ k, U k 0 = 0) :
    HasDerivAt (fun s => ∑ k ∈ S, U k s * V k s)
      (∑ k ∈ S, dU k * V k 0) 0 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      simpa using (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  | @insert k S hk ih =>
      have hterm : HasDerivAt (fun s => U k s * V k s)
          (dU k * V k 0) 0 := by
        have h := (hU k).mul (hV k)
        change HasDerivAt (fun s => U k s * V k s)
          (dU k * V k 0 + U k 0 * dV k) 0 at h
        simpa only [hzero k, zero_mul, add_zero] using h
      have h := hterm.add ih
      change HasDerivAt
        (fun s => U k s * V k s + ∑ j ∈ S, U j s * V j s)
        (dU k * V k 0 + ∑ j ∈ S, dU j * V j 0) 0 at h
      simpa only [Finset.sum_insert hk] using h

/-- Along the first coordinate axis, the derivative of the convection
term at zero is the square of the longitudinal velocity derivative. -/
theorem longitudinal_transport_at_origin
    {d : ℕ} (U V : Fin (d + 1) → ℝ → ℝ)
    (dU dV : Fin (d + 1) → ℝ)
    (hU : ∀ k, HasDerivAt (U k) (dU k) 0)
    (hV : ∀ k, HasDerivAt (V k) (dV k) 0)
    (hzero : ∀ k, U k 0 = 0)
    (heven : ∀ j : Fin d, ∀ s, U j.succ (-s) = U j.succ s)
    (hlong : V 0 0 = dU 0) :
    HasDerivAt (fun s => ∑ k, U k s * V k s) ((dU 0)^2) 0 := by
  have htrans (j : Fin d) : dU j.succ = 0 :=
    derivative_zero_of_even (hU j.succ) (heven j)
  have hsum : (∑ k, dU k * V k 0) = (dU 0)^2 := by
    rw [Fin.sum_univ_succ]
    simp [htrans, hlong, pow_two]
  rw [← hsum]
  exact derivative_transport_sum Finset.univ U V dU dV hU hV hzero

end EAS.OriginTransport

#print axioms EAS.OriginTransport.derivative_zero_of_even
#print axioms EAS.OriginTransport.derivative_transport_sum
#print axioms EAS.OriginTransport.longitudinal_transport_at_origin
