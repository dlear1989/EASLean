import SecondGradient
import SecondDamping
import PDE.Spaces.Sobolev.Calculus.LipschitzCompactSupport
namespace EAS.Second
open MeasureTheory Set Metric
open scoped NNReal
noncomputable section
variable {d : ℕ} {σ : ℝ} {M U : ℝ} {K H R : ℝ≥0}
local notation "X" => OriginSpace d

open AlignmentIntegrability SingularConvolution
open scoped ENNReal Sobolev
open SobolevSpace

def rate (d : ℕ) (σ M mass U K R H : ℝ) :=
  σ * ((H*M + K*R)*unitKernelMass d σ + ((σ+3)*(2*U)+K)*mass) +
    H*(M*unitKernelMass d σ + mass) + K*(R*unitKernelMass d σ + σ*mass)

set_option maxHeartbeats 900000 in
theorem partial_bound {ρ v : X → ℝ} {D : X → X →L[ℝ] ℝ}
    (i : Fin (d+1)) (hs : 0 ≤ σ) (hd : σ < (d:ℝ)+1)
    (hi : Integrable ρ) (hm : ∀ a, |ρ a| ≤ M) (hu : ∀ a, |v a| ≤ U)
    (hr : LipschitzWith R ρ) (hk : LipschitzWith K v)
    (hv : ∀ x, HasFDerivAt v (D x) x) (hD : LipschitzWith H D) (x y : X) :
    |(fderiv ℝ (alignment σ ρ v) x) (EuclideanSpace.single i 1) -
      (fderiv ℝ (alignment σ ρ v) y) (EuclideanSpace.single i 1)| ≤
      rate d σ M (∫ w, |ρ w|) U K R H * ‖x-y‖ := by
  have he (z : X) := (AlignmentFrechet.hasFDerivAt ρ v D hs hd hi hm hk hu hv z).fderiv
  rw [he x,he y, AlignmentFrechet.gradient_apply_single, AlignmentFrechet.gradient_apply_single]
  unfold AlignmentDerivativeLimit.gradient
  rw [sub_sub_sub_comm,← mul_sub]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_neg,abs_of_nonneg hs]
  have hxy : |D x (EuclideanSpace.single i 1) - D y (EuclideanSpace.single i 1)| ≤
      (H:ℝ)*‖x-y‖ := by
    have h := (D x - D y).le_opNorm (EuclideanSpace.single i 1)
    simp only [sub_apply,Real.norm_eq_abs,PiLp.norm_single,abs_one,mul_one] at h
    exact h.trans (by simpa only [dist_eq_norm] using hD.dist_le_mul x y)
  have hc := product_sub hxy (norm_convolution_le hs hd hi hm x)
    (AlignmentFrechet.coordinate_bound (fun z => (hv z).le_of_lipschitz hk) y i)
    (convolution_bound hs hd hi hm hr x y)
  refine (add_le_add (mul_le_mul_of_nonneg_left
    (gradient_term_bound i hs hd hi hm hu hr hk hv hD x y) hs) hc).trans ?_
  exact le_of_eq (by unfold rate; ring)

theorem rate_nonneg (d : ℕ) {mass K R H : ℝ}
    (hs : 0 ≤ σ) (hm : 0 ≤ M) (ha : 0 ≤ mass) (hu : 0 ≤ U)
    (hk : 0 ≤ K) (hr : 0 ≤ R) (hh : 0 ≤ H) :
    0 ≤ rate d σ M mass U K R H := by
  have hj : 0 ≤ unitKernelMass d σ := integral_nonneg (fun _ => by positivity)
  unfold rate
  positivity

theorem weak_second {ρ v : X → ℝ} {D : X → X →L[ℝ] ℝ}
    (i j : Fin (d+1)) (hs : 0 ≤ σ) (hd : σ < (d:ℝ)+1)
    (hi : Integrable ρ) (hm : ∀ a, |ρ a| ≤ M) (hu : ∀ a, |v a| ≤ U)
    (hr : LipschitzWith R ρ) (hk : LipschitzWith K v)
    (hv : ∀ x, HasFDerivAt v (D x) x) (hD : LipschitzWith H D) :
    ∃ g : X → ℝ, HasWeakDerivativeOn univ [i,j] (alignment σ ρ v) g ∧
      ∀ x, ‖g x‖ ≤ rate d σ M (∫ w, |ρ w|) U K R H := by
  let B := rate d σ M (∫ w, |ρ w|) U K R H
  have hb : 0 ≤ B := rate_nonneg d hs ((abs_nonneg _).trans (hm 0))
    (integral_nonneg (fun _ => abs_nonneg _)) ((abs_nonneg _).trans (hu 0))
    K.coe_nonneg R.coe_nonneg H.coe_nonneg
  let f := alignment σ ρ v
  have hl : LipschitzWith ⟨B,hb⟩ (∂[i] f) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq, dist_eq_norm]
    exact partial_bound i hs hd hi hm hu hr hk hv hD x y
  have hA := AlignmentFrechet.hasFDerivAt ρ v D hs hd hi hm hk hu hv
  have h1 : HasWeakDerivativeOn univ [i] f (∂[i] f) := by
    have hL : LipschitzWith (Real.toNNReal (((d+1 : ℕ):ℝ)*((σ+1)*K*
        (M*unitKernelMass d σ + ∫ w, |ρ w|)))) f := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      rw [dist_eq_norm,dist_eq_norm]
      refine ((convex_univ (𝕜 := ℝ) (E := X)).norm_image_sub_le_of_norm_hasFDerivWithin_le
        (fun z _ => (hA z).hasFDerivWithinAt)
        (fun z _ => AlignmentCbOne.gradient_norm_le ρ v D hs hd hi hm hk hv z)
        (mem_univ y) (mem_univ x)).trans ?_
      exact mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) (norm_nonneg _)
    exact GraphSpace.hasWeakDerivativeOn_partialDeriv_of_lipschitzWith hL i
  refine ⟨_,h1.append_single j (GraphSpace.hasWeakDerivativeOn_partialDeriv_of_lipschitzWith hl j),?_⟩
  intro x
  exact ((fderiv ℝ (∂[i] f) x).le_opNorm (EuclideanSpace.single j 1)).trans
    (by simp only [PiLp.norm_single,Real.norm_eq_abs,abs_one,mul_one]; exact norm_fderiv_le_of_lipschitz ℝ hl)

end
end EAS.Second
#print axioms EAS.Second.weak_second


