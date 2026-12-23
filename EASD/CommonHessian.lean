import EASD.HomogeneousJacobian
import EASD.CommonColumns
open PDE
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace EAS.MixedSobolev EAS.DataApproximation
open EAS.HomogeneousEmbedding EAS.HomogeneousInterpolation
local notation "Pt" => EAS.MixedSobolev.Point
open scoped ENNReal Sobolev Topology
namespace EAS.UniformTime
noncomputable section
variable {n k : ℕ}

theorem operator_bounds (V : W^{2,∞}(ℝ^n; Pt n)) (u : Pt n → Pt n)
    (hu : ContDiff ℝ 2 u)
    (hb : (V.val (baseIndex n 2) : Pt n → Pt n) =ᵐ[volume] u)
    (x : Pt n) :
    ‖fderiv ℝ u x‖ ≤ n * ‖V‖ ∧ ‖iteratedFDeriv ℝ 2 u x‖ ≤ n * (n * ‖V‖) := by
  constructor
  · apply (operator_norm_le_columns _).trans
    change (∑ i : Fin n, ‖iteratedPartialDeriv [i] u x‖) ≤ _
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
      (Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
        column_bound V u hu hb [i] (by simp) x))
  · have hd := (hu.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
    have hc (i j : Fin n) :
        ‖(partialDeriv i (fderiv ℝ u) x) (EuclideanSpace.single j 1)‖ ≤ ‖V‖ := by
      let L : (Pt n →L[ℝ] Pt n) →L[ℝ] Pt n := ContinuousLinearMap.apply ℝ (Pt n) (EuclideanSpace.single j 1)
      have hh := L.hasFDerivAt.comp x hd.hasFDerivAt
      have hh' : fderiv ℝ (partialDeriv j u) x =
          L.comp (fderiv ℝ (fderiv ℝ u) x) := hh.fderiv
      have hz := column_bound V u hu hb [i,j] (by simp) x
      change ‖fderiv ℝ (partialDeriv j u) x (EuclideanSpace.single i 1)‖ ≤ _ at hz
      rw [hh'] at hz
      exact hz
    have hc' (i : Fin n) : ‖partialDeriv i (fderiv ℝ u) x‖ ≤ n * ‖V‖ := by
      apply (operator_norm_le_columns _).trans
      simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
        (Finset.sum_le_sum (s := Finset.univ) (fun j _ => hc i j))
    have he : ‖fderiv ℝ (fderiv ℝ u) x‖ = ‖iteratedFDeriv ℝ 2 u x‖ := by
      rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    rw [← he]
    apply (PDE.norm_fderiv_le_sum_norm_partialDeriv _ x).trans
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
      (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hc' i))

theorem velocity_derivative_bounds [NeZero n] (hk : (n : ℝ) < 2 * k) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ (U : Flow n k) (u : Pt n → Pt n), ContDiff ℝ 2 u →
      (U.val.1 : Pt n → Pt n) =ᵐ[volume] u →
      ∀ x, ‖fderiv ℝ u x‖ ≤ H * (‖U.val.1‖ + topWordEnergy U) ∧
        ‖iteratedFDeriv ℝ 2 u x‖ ≤ H * (‖U.val.1‖ + topWordEnergy U) := by
  obtain ⟨C,hC,hb⟩ := article_velocity_W2Infinity
    (by push_cast; linarith : (n : ℝ) / 2 + 1 < (k+1 : ℕ))
  refine ⟨(n + (n:ℝ)*n)*C,by positivity,fun U u hu he x => ?_⟩
  obtain ⟨V,hV,hv⟩ := hb U
  obtain ⟨h1,h2⟩ := operator_bounds V u hu (hV.trans he) x
  have hw := hv.trans (mul_le_mul_of_nonneg_left (velocity_norm_le_base_add_energy U) hC)
  have ht := mul_le_mul_of_nonneg_left hw (show (0:ℝ) ≤ n+n*(n:ℝ) by positivity)
  have hh : 0 ≤ (n:ℝ)*‖V‖ := by positivity
  have hh' : 0 ≤ (n:ℝ)*(n*‖V‖) := by positivity
  constructor <;> linarith only [h1,h2,ht,hh,hh']

end
end EAS.UniformTime
#print axioms EAS.UniformTime.operator_bounds
#print axioms EAS.UniformTime.velocity_derivative_bounds
