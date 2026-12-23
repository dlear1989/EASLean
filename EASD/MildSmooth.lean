import EASD.MildLinearSolve
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace EAS.Mild
noncomputable section
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
variable {T S a ε B : ℝ} (K : Kernel X ε B) (hT : 0 ≤ T) (hS : 0 ≤ S)
    (ha : 0 ≤ a) (he : a + S ≤ T)



theorem Kernel.smooth_inverse {f u : Path X T} (hu : K.Solves hT f u) :
    ∃ G : Path X T → Path X T, G f = u ∧ ContDiffAt ℝ (⊤ : ℕ∞) G f ∧
      ∀ᶠ g in 𝓝 f, K.Solves hT g (G g) := by
  obtain ⟨L,hL⟩ := K.linear_equiv hT u
  have hc := (K.residual_smooth hT).contDiffAt (x := u)
  have hn : (↑(⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by norm_num
  have hh := (K.solves_residual_iff hT u f).mp hu
  subst f
  refine ⟨hc.localInverse hL hn,hc.localInverse_apply_image hL hn,hc.to_localInverse hL hn,?_⟩
  filter_upwards [(hc.hasStrictFDerivAt hL hn).eventually_right_inverse] with g hg
  exact (K.solves_residual_iff hT _ _).mpr hg

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem Kernel.smooth_family {f v : Y → Path X T} {x : Y}
    (hf : ContDiffAt ℝ (⊤ : ℕ∞) f x) (hv : ∀ᶠ y in 𝓝 x, K.Solves hT (f y) (v y)) :
    ContDiffAt ℝ (⊤ : ℕ∞) v x := by
  obtain ⟨G,_,hg,he⟩ := K.smooth_inverse hT hv.self_of_nhds
  apply (hg.comp x hf).congr_of_eventuallyEq
  filter_upwards [hv,hf.continuousAt.eventually he] with y hy hh
  exact K.unique_solution hT hy hh

theorem Kernel.open_solvable : IsOpen {f : Path X T | ∃ u, K.Solves hT f u} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro f ⟨u,hu⟩
  obtain ⟨G,_,_,he⟩ := K.smooth_inverse hT hu
  exact he.mono (fun g hg => ⟨G g,hg⟩)

end
end EAS.Mild
#print axioms EAS.Mild.Kernel.smooth_inverse
#print axioms EAS.Mild.Kernel.smooth_family
#print axioms EAS.Mild.Kernel.open_solvable