import EASD.ProjectionForce
open MeasureTheory EAS.HomogeneousInterpolation
open Set Metric PDE
open Filter Topology
open scoped Laplacian InnerProductSpace
namespace EAS.Viscous
noncomputable section
variable {n : ℕ} {T : ℝ}

/-- Viscous maximum principle for the physical Euler–alignment equation.
No spatial maximum or decay at infinity is assumed. -/
theorem velocity_maximum [NeZero n] {σ ε M V N B : ℝ} (hs : 0 < σ) (hd : σ < n)
    (hε : 0 ≤ ε) (hB : 0 ≤ B)
    {ρ : ℝ → Point n → ℝ} {u : ℝ → Point n → Point n}
    (hc : ContinuousOn (fun p : ℝ × Point n => u p.1 p.2) (Icc 0 T ×ˢ univ))
    (hu : ∀ t ∈ Icc 0 T, ∀ x, ‖u t x‖ ≤ V)
    (hi : ∀ x, ‖u 0 x‖ ≤ B)
    (hr : ∀ t ∈ Ioo 0 T, Integrable (ρ t) ∧ (∀ y, |ρ t y| ≤ M) ∧
      (∀ y, 0 ≤ ρ t y) ∧ (∫ y, |ρ t y|) ≤ N)
    (hp : ∀ t ∈ Ioo 0 T, ∀ x, ContDiffAt ℝ 2 (u t) x ∧
      HasDerivAt (fun s => u s x)
        (ε • Δ (u t) x - fderiv ℝ (u t) x (u t x) + physicalAlignment σ (ρ t) (u t) x) t) :
    ∀ a ∈ Icc 0 T, ∀ y, ‖u a y‖ ≤ B := by
  intro a ha y
  by_cases hz : ‖u a y‖ = 0
  · exact hz.trans_le hB
  obtain ⟨l,hl,he⟩ := exists_dual_vector ℝ (u a y) hz
  have he' : l (u a y) = ‖u a y‖ := by simpa using he
  have hlb (z : Point n) : l z ≤ ‖z‖ := by
    have hh := l.le_opNorm z
    rw [hl,one_mul,Real.norm_eq_abs] at hh
    exact (le_abs_self _).trans hh
  let C := M * (∫ z : Point n, nearKernel σ z) + N
  let v := fun t x => l (u t x)
  rw [← he']
  apply comparison_interior (v := v) (M := V) (U := V) hB
    (le_max_left 0 C) hε (l.continuous.comp_continuousOn hc)
    (fun t ht x => (hlb _).trans (hu t ht x)) (fun x => (hlb _).trans (hi x)) _ a ha y
  intro t ht x _
  obtain ⟨hx,hdt⟩ := hp t ht x
  have hv : ContDiffAt ℝ 2 (v t) x := l.contDiff.contDiffAt.comp x hx
  have htime := l.hasFDerivAt.comp_hasDerivAt t hdt
  refine ⟨hv,htime.differentiableAt,fun S hS =>
    ⟨u t x, hu t (Ioo_subset_Icc_self ht) x, ?_⟩⟩
  have hct : Continuous (u t) := continuous_iff_continuousAt.mpr
    (fun z => (hp t ht z).1.continuousAt)
  obtain ⟨hir,hbr,hpr,hn⟩ := hr t ht
  have hforce := projection_force hs hd hir hbr hpr hct (hu t (Ioo_subset_Icc_self ht)) x l hS
  have hm : M * (∫ z : Point n, nearKernel σ z) + (∫ y, |ρ t y|) ≤ max 0 C :=
    (show _ ≤ C from add_le_add_right hn _).trans (le_max_right _ _)
  have hg := hforce.trans (mul_le_mul_of_nonneg_right hm (sub_nonneg.mpr (hS x)))
  have ht' : deriv (fun s => v s x) t = _ := htime.deriv
  have hlap : PDE.laplacian (v t) x = l (Δ (u t) x) :=
    hv.coordinate_laplacian_eq_laplacian.trans (hx.laplacian_CLM_comp_left (l := l))
  have hder : fderiv ℝ (v t) x = l.comp (fderiv ℝ (u t) x) :=
    (l.hasFDerivAt.comp x (hx.differentiableAt (by decide)).hasFDerivAt).fderiv
  rw [ht',hlap,hder,ContinuousLinearMap.comp_apply,map_add,map_sub,map_smul,smul_eq_mul]
  exact add_le_add_right hg _

end
end EAS.Viscous
#print axioms EAS.Viscous.velocity_maximum
