import EASD.HeatCoupled
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace EAS.Mild
noncomputable section
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

structure TransportFamily (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y] where
  op : PosTime → Y →L[ℝ] Y →L[ℝ] Y
  continuous : Continuous (fun z : PosTime × Y × Y => op z.1 z.2.1 z.2.2)
  C : ℝ
  nonneg : 0 ≤ C
  bound : ∀ t : PosTime, ∀ u v, ‖op t u v‖ ≤ C * (1 + t.val ^ (-(1/2 : ℝ))) * ‖u‖ * ‖v‖

variable (D : PosTime → X →L[ℝ] Y →L[ℝ] X)
  (A : PosTime → X →L[ℝ] Y →L[ℝ] Y) (V : TransportFamily Y) {ε : ℝ}

def scaledCoupling (ε r : ℝ) : (X × Y) →L[ℝ] (X × Y) →L[ℝ] X × Y :=
  if ht : 0 < ε*r then
    coupled (D ⟨ε*r,ht⟩) (A ⟨ε*r,ht⟩) (V.op ⟨ε*r,ht⟩)
  else 0

theorem scaledCoupling_apply {r : ℝ} (ht : 0 < ε*r) (x y : X × Y) :
    scaledCoupling D A V ε r x y =
      (-D ⟨ε*r,ht⟩ x.1 y.2, A ⟨ε*r,ht⟩ x.1 y.2 - V.op ⟨ε*r,ht⟩ x.2 y.2) := by
  rw [scaledCoupling, dite_eq_left ht, coupled_apply]

theorem scaledCoupling_continuous (hε : 0 < ε)
    (hd : Continuous (fun z : PosTime × X × Y => D z.1 z.2.1 z.2.2))
    (ha : Continuous (fun z : PosTime × X × Y => A z.1 z.2.1 z.2.2)) :
    ContinuousOn (fun z : ℝ × (X × Y) × (X × Y) => scaledCoupling D A V ε z.1 z.2.1 z.2.2)
      (Ioi 0 ×ˢ univ) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let S := (Ioi (0 : ℝ) ×ˢ (univ : Set ((X × Y) × (X × Y))))
  let τ : S → PosTime := fun z => ⟨ε*z.val.1,mul_pos hε z.property.1⟩
  have hc : Continuous τ := by unfold τ; fun_prop
  have hx : Continuous (fun z : S => (τ z,z.val.2.1.1,z.val.2.2.2)) := by fun_prop
  have hy : Continuous (fun z : S => (τ z,z.val.2.1.2,z.val.2.2.2)) := by fun_prop
  apply ((hd.comp hx).neg.prodMk ((ha.comp hx).sub (V.continuous.comp hy))).congr
  intro z
  exact (scaledCoupling_apply D A V (mul_pos hε z.property.1) z.val.2.1 z.val.2.2).symm

theorem scaledCoupling_bound (hε : 0 < ε) {d a : ℝ} (hd : 0 ≤ d) (ha : 0 ≤ a)
    (hD : ∀ t : PosTime, ∀ x y, ‖D t x y‖ ≤ d * t.val ^ (-(1/2 : ℝ)) * ‖x‖ * ‖y‖)
    (hA : ∀ t : PosTime, ∀ x y, ‖A t x y‖ ≤ a * ‖x‖ * ‖y‖)
    (r : ℝ) (hr : 0 < r) :
    ‖scaledCoupling D A V ε r‖ ≤ weight ε (d+a+V.C) r := by
  have ht := mul_pos hε hr
  let t : PosTime := ⟨ε*r,ht⟩
  rw [scaledCoupling, dite_eq_left ht]
  have hv := V.nonneg
  have hp : 0 ≤ t.val ^ (-(1/2 : ℝ)) := Real.rpow_nonneg ht.le _
  apply (coupled_norm _ _ _ (mul_nonneg hd hp) ha
    (mul_nonneg hv (add_nonneg zero_le_one hp)) (hD t) (hA t) (V.bound t)).trans
  change _ ≤ (d+a+V.C) * (1 + t.val ^ (-(1/2 : ℝ)))
  nlinarith only [hd, mul_nonneg ha hp]

end
end EAS.Mild
#print axioms EAS.Mild.scaledCoupling
#print axioms EAS.Mild.scaledCoupling_apply
#print axioms EAS.Mild.scaledCoupling_continuous
#print axioms EAS.Mild.scaledCoupling_bound