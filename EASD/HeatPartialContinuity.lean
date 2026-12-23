import EASD.HeatDilation
open MeasureTheory EAS.MixedSobolev HeatEquation.WholeSpace Filter Set
open scoped ENNReal Topology
namespace EAS.Mild
noncomputable section
variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]


def rootTime (t : PosTime) : PosTime :=
  ⟨Real.sqrt t.val, Real.sqrt_pos.mpr t.property⟩

def invRootTime (t : PosTime) : PosTime :=
  ⟨(rootTime t).val⁻¹, show 0 < (rootTime t).val⁻¹ from inv_pos.mpr (rootTime t).property⟩

theorem rootTime_continuous : Continuous rootTime :=
  (Real.continuous_sqrt.comp continuous_subtype_val).subtype_mk _

theorem invRootTime_continuous : Continuous invRootTime :=
  ((continuous_subtype_val.comp rootTime_continuous).inv₀
    (fun t => (rootTime t).property.ne')).subtype_mk _


theorem partial_dilation (t : PosTime) (u : HeatLp n p F) (i : Fin n) :
    heatPartial p F t.property i u =
      (invRootTime t).val • dilateLp (invRootTime t)
        (heatPartial p F one_pos i (dilateLp (rootTime t) u)) := by
  let a := rootTime t
  let b := invRootTime t
  let v := dilateLp a u
  let w := heatPartial p F one_pos i v
  have he : gaussianFlow t.val u = fun x => gaussianFlow 1 v (b.val • x) := by
    have ha : ⇑v =ᵐ[volume] fun y => u (a.val • y) :=
      Lp.coeFn_compSMul volume p _ _ u
    rw [heat_congr one_pos ha]
    exact gaussianFlow_eq_comp_smul t.property u
  have hd (x : Point n) : PDE.partialDeriv i (gaussianFlow t.val u) x =
      b.val • PDE.partialDeriv i (gaussianFlow 1 v) (b.val • x) := by
    let m : Fin 1 → Point n := fun _ => EuclideanSpace.single i 1
    change fderiv ℝ (gaussianFlow t.val u) x (m 0) = b.val • fderiv ℝ (gaussianFlow 1 v) (b.val • x) (m 0)
    rw [← iteratedFDeriv_one_apply, ← iteratedFDeriv_one_apply, he,
      iteratedFDeriv_comp_const_smul b.val
        ((contDiff_gaussianFlow one_pos Fact.out (Lp.memLp v)).of_le (by exact_mod_cast le_top)), pow_one]
    rfl
  have hh := (Measure.quasiMeasurePreserving_smul volume b.property.ne').ae_eq_comp
    (heatPartial_ae p F one_pos i v)
  apply Lp.ext
  apply (heatPartial_ae p F t.property i u).trans
  apply EventuallyEq.symm
  apply (Lp.coeFn_smul b.val (dilateLp b w)).trans
  filter_upwards [Lp.coeFn_compSMul volume p b.val b.property.ne' w, hh] with x hx hy
  change w (b.val • x) = PDE.partialDeriv i (gaussianFlow 1 v) (b.val • x) at hy
  rw [Pi.smul_apply, dilateLp, hx, hy, hd]

theorem partial_continuous (hp : p ≠ ∞) (i : Fin n) :
    Continuous (fun z : PosTime × HeatLp n p F => heatPartial p F z.1.property i z.2) := by
  rw [show (fun z : PosTime × HeatLp n p F => heatPartial p F z.1.property i z.2) = _ from funext (fun z => partial_dilation z.1 z.2 i)]
  have hi := invRootTime_continuous.comp (continuous_fst (Y := HeatLp n p F))
  have hr := rootTime_continuous.comp (continuous_fst (Y := HeatLp n p F))
  have hu := (dilateLp_continuous (F := F) (n := n) hp).comp (hr.prodMk continuous_snd)
  have hv := (heatPartial p F one_pos i).continuous.comp hu
  have hw := (dilateLp_continuous (n := n) (F := F) hp).comp (hi.prodMk hv)
  exact (continuous_subtype_val.comp hi).smul hw

end
end EAS.Mild
#print axioms EAS.Mild.rootTime
#print axioms EAS.Mild.invRootTime
#print axioms EAS.Mild.rootTime_continuous
#print axioms EAS.Mild.invRootTime_continuous
#print axioms EAS.Mild.partial_dilation
#print axioms EAS.Mild.partial_continuous