import EASD.CommonSize
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace EAS.MixedSobolev EAS.DataApproximation
open EAS.HomogeneousEmbedding EAS.HomogeneousInterpolation
local notation "Pt" => EAS.MixedSobolev.Point
open scoped ENNReal Sobolev Topology
namespace EAS.UniformTime
noncomputable section
variable {n k : ℕ} [NeZero n]
variable (hk : (n : ℝ) < 2 * k)

def gradientRate (H : ℝ) (U : Flow n k) (r : Mass n) (g : Grad n) :=
  (2 + (n : ℝ)) * (H * (‖U.val.1‖ + topWordEnergy U)) * ‖g‖ +
    (n : ℝ) * (H * (‖U.val.1‖ + topWordEnergy U)) * ‖r‖

def jointRate (P Q H : ℝ) (U : Flow n k) (S : W^{k+1,2}(ℝ^n)) (r : Mass n) (g : Grad n) :=
  P * densityNormRate hk U S +
    Q * manuscriptVelocityRate (by push_cast; linarith : (n : ℝ) < 2 * (k+1 : ℕ)) U S r +
    gradientRate H U r g

theorem joint_quadratic {P Q H : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hH : 0 ≤ H) :
    ∃ C : ℝ, 0 < C ∧ ∀ (U : Flow n k) (S : W^{k+1,2}(ℝ^n)) (r : Mass n) (g : Grad n),
      jointRate hk P Q H U S r g ≤ C * size U S r g ^ 2 := by
  have hm : (n : ℝ) < 2 * (k+1 : ℕ) := by push_cast; linarith
  obtain ⟨J,hJ,hj⟩ := jacobian_bound hm
  obtain ⟨D,hD,hd⟩ := density_gradient_embedding_bound hk
  let C := P*(J+D) + Q*(J+D+1+J+1) + ((2+n)*H+n*H)
  refine ⟨C+1,by unfold C; positivity,fun U S r g => ?_⟩
  let X := size U S r g
  obtain ⟨hx,he,hs,hr,hg,hv,hu,ht⟩ := size_bounds U S r g
  have hx0 : 0 ≤ X := zero_le_one.trans hx
  have ht0 : 0 ≤ topWordEnergy U := Real.sqrt_nonneg _
  have j := (hj U).trans (mul_le_mul_of_nonneg_left hv hJ)
  have d := (hd S).trans (mul_le_mul_of_nonneg_left hs hD)
  have hgs : 0 ≤ densityGradientSize hk S := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have d' := (le_add_of_nonneg_left hgs).trans d
  have hdens : densityNormRate hk U S ≤ (J+D)*X^2 := by
    calc
      _ ≤ J*X*X+D*X*X := add_le_add
        (mul_le_mul j he (Real.sqrt_nonneg _) (mul_nonneg hJ hx0))
        (mul_le_mul d ht ht0 (mul_nonneg hD hx0))
      _ = _ := by ring
  have hvel : manuscriptVelocityRate hm U S r ≤ (J+D+1+J+1)*X^2 := by
    calc
      _ ≤ (J*X+D*X+X)*X+J*X*X+X*X := add_le_add (add_le_add
        (mul_le_mul (add_le_add (add_le_add j d') hr) ht ht0 (by positivity))
        (mul_le_mul j hs (norm_nonneg _) (by positivity)))
        (mul_le_mul hr hu (norm_nonneg _) hx0)
      _ = _ := by ring
  have hgrad : gradientRate H U r g ≤ ((2+n)*H+n*H)*X^2 := by
    calc
      _ ≤ (2+(n:ℝ))*(H*X)*X+(n:ℝ)*(H*X)*X := by
        unfold gradientRate
        gcongr
      _ = _ := by ring
  calc
    _ ≤ P*((J+D)*X^2)+Q*((J+D+1+J+1)*X^2)+((2+n)*H+n*H)*X^2 :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left hdens hP)
        (mul_le_mul_of_nonneg_left hvel hQ)) hgrad
    _ = C * X^2 := by unfold C; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (sq_nonneg _)

end
end EAS.UniformTime
#print axioms EAS.UniformTime.joint_quadratic
