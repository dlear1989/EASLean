import EASD.HeatFreePath
import PDE.Analysis.MeasureTheory.Lp.Composition.DilationOrbit
import PDE.Analysis.MeasureTheory.LpNorm
open MeasureTheory EAS.MixedSobolev HeatEquation.WholeSpace Filter Set
open scoped ENNReal Topology
namespace EAS.Mild
noncomputable section
variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]
abbrev PosTime := Ioi (0 : ℝ)

def dilateLp (a : PosTime) (u : HeatLp n p F) :=
  Lp.compSMul volume p a.val a.property.ne' u

theorem dilateLp_continuous (hp : p ≠ ∞) :
    Continuous (fun z : PosTime × HeatLp n p F => dilateLp z.1 z.2) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  have hc : ContinuousAt (fun w : PosTime × HeatLp n p F => w.1.val) z :=
    continuous_subtype_val.continuousAt.comp continuousAt_fst
  have hfixed : Tendsto (fun w : PosTime × HeatLp n p F => dilateLp w.1 z.2)
      (𝓝 z) (𝓝 (dilateLp z.1 z.2)) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    have h := (tendsto_eLpNorm_comp_smul_sub (Lp.memLp z.2) Fact.out hp
      z.1.property.ne').comp hc
    exact h.congr fun w => (eLpNorm_congr_ae
      ((Lp.coeFn_compSMul volume p _ _ z.2).sub (Lp.coeFn_compSMul volume p _ _ z.2))).symm
  have hd : Tendsto (fun w : PosTime × HeatLp n p F => dilateLp w.1 (w.2-z.2))
      (𝓝 z) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [dilateLp,Lp.norm_compSMul,finrank_euclideanSpace_fin]
    have ha : 0 < z.1.val := z.1.property
    have hh : ContinuousAt (fun w : PosTime × HeatLp n p F =>
        |(w.1.val ^ n)⁻¹| ^ (1 / p).toReal * ‖w.2-z.2‖) z := by
      fun_prop (disch := positivity)
    simpa using hh.tendsto
  have he := hd.add hfixed
  simp only [dilateLp,map_sub,sub_add_cancel,zero_add] at he
  exact he

end
end EAS.Mild
#print axioms EAS.Mild.dilateLp
#print axioms EAS.Mild.dilateLp_continuous