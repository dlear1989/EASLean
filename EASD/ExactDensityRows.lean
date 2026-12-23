import EASD.ExactRows
open PDE
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace EAS.MixedSobolev EAS.DataApproximation
open EAS.HomogeneousEmbedding EAS.HomogeneousInterpolation
local notation "Pt" => EAS.MixedSobolev.Point
open scoped Gradient Laplacian ENNReal Sobolev Topology
namespace EAS.UniformTime
noncomputable section
variable {n k : ℕ}

theorem integrate_norm {N F : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn N (Icc a b)) (hn : ∀ s, 0 ≤ N s)
    (hf : ContinuousOn F (Icc a b)) (hp : ∀ s ∈ Ioo a b, 0 ≤ F s)
    (hd : ∀ s ∈ Ioo a b, DifferentiableAt ℝ (fun t => N t ^ 2) s ∧
      deriv (fun t => N t ^ 2) s ≤ 2 * F s * N s) :
    N b ≤ N a + ∫ s in a..b, F s := by
  have he (s : ℝ) := Real.sqrt_sq (hn s)
  have hh := energy_sqrt_integrated (E := fun s => N s ^ 2) hab (hc.pow 2)
    (fun s _ => sq_nonneg _) (fun s hs => (hd s hs).1) hf.integrableOn_Icc
  rw [← he b,← he a]
  apply hh
  intro δ hδ s hs
  have h := sqrt_energy_deriv_le (hd s hs).1.hasDerivAt (sq_nonneg _) hδ
    (le_refl 0) (hp s hs) (by simpa only [he,mul_zero,zero_mul,zero_add] using (hd s hs).2)
  simpa only [zero_mul,zero_add] using h

theorem density_rows {m : ℕ}
    (A : Fin n → W^{1,∞}(ℝ^n)) (R : ℝ → W^{m+2,2}(ℝ^n))
    (V : W^{m+2,2}(ℝ^n)) (Q : W^{m,2}(ℝ^n))
    (W : JetIndex n m → Lp ℝ 2 (volume : Measure (Pt n)))
    (t ε : ℝ) (hε : 0 ≤ ε) (hR : HasDerivAt R V t)
    (hpde : RegularizedDensityPDE A (R t) V Q ε)
    (hcomm : DensityRowCommutator A (R t) W) :
    let N := fun s => ‖lowerOrderCLM (by omega : m ≤ m+2) (R s)‖
    DifferentiableAt ℝ (fun s => N s ^ 2) t ∧
    deriv (fun s => N s ^ 2) t ≤
      (∑ j : Fin n, ‖(A j).val (singleDerivIndex n j)‖) * N t ^ 2 +
      2 * ((∑ a, ‖W a‖) + (Fintype.card (JetIndex n m) : ℝ) * ‖Q‖) * N t := by
  let N := fun s => ‖lowerOrderCLM (by omega : m ≤ m+2) (R s)‖
  have hh := selected_energy densityIndexJet densityIndexJet_injective A
    (fun a => regularizedDensityRowCLM a (R t))
    (fun a s => regularizedDensityBaseCLM a (R s))
    (fun a => regularizedDensityBaseCLM a V)
    (fun a => wholeSpaceL2Equiv.symm (densityRowSource W Q a)) t ε hε
    (fun a => (regularizedDensityBaseCLM a).hasFDerivAt.comp_hasDerivAt t hR)
    (fun _ => rfl) (regularized_density_equation_from_pde A (R t) V Q W ε hpde hcomm)
    N (fun s => selected_density_sq (R s)) (norm_nonneg _)
  simp only [wholeSpaceL2Equiv.symm.norm_map] at hh
  exact ⟨hh.1,hh.2.trans (add_le_add_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (densityRowSource_sum_bound W Q) (by norm_num : (0:ℝ) ≤ 2))
    (norm_nonneg _)) _)⟩

end
end EAS.UniformTime
#print axioms EAS.UniformTime.integrate_norm
#print axioms EAS.UniformTime.density_rows