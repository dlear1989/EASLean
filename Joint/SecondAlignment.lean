import EASD.PhysicalAlignmentHigh
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import SecondScalar
import SecondRepresentatives
namespace EAS.Second
open MeasureTheory Set Metric
open scoped NNReal
noncomputable section
variable {d : ℕ} {σ : ℝ} {M U : ℝ} {K H R : ℝ≥0}
local notation "X" => OriginSpace d

def boundC (d : ℕ) (σ : ℝ) :=
  let n := ((d+1:ℕ):ℝ)
  let A := n^2 * (σ+1) * SingularConvolution.unitKernelMass d σ
  max (max A (n^2)) (max (2*σ*n) (2*σ*(σ+3)))

theorem rate_bound (d : ℕ) {mass : ℝ} (hm : 0 ≤ M) (hu : 0 ≤ U)
    (ha : 0 ≤ mass) (K R H : ℝ≥0) :
    rate d σ M mass U (dimScale d K) (dimScale d R) (dimScale d (dimScale d H)) ≤
      boundC d σ * ((M+mass)*H + K*(R:ℝ) + mass*(K+U)) := by
  let n := ((d+1:ℕ):ℝ)
  let A := n^2 * (σ+1) * SingularConvolution.unitKernelMass d σ
  have he (k : ℝ≥0) : (dimScale d k : ℝ) = n*k := by
    simp [dimScale,n]
  have h1 : A ≤ boundC d σ := le_max_of_le_left (le_max_left _ _)
  have h2 : n^2 ≤ boundC d σ := le_max_of_le_left (le_max_right _ _)
  have h3 : 2*σ*n ≤ boundC d σ := le_max_of_le_right (le_max_left _ _)
  have h4 : 2*σ*(σ+3) ≤ boundC d σ := le_max_of_le_right (le_max_right _ _)
  calc
    _ = A * (M*H+(K:ℝ)*R) + n^2*(mass*H) + (2*σ*n)*(mass*K) +
        (2*σ*(σ+3))*(mass*U) := by
      simp only [rate,he,A]
      ring
    _ ≤ boundC d σ * (M*H+(K:ℝ)*R) + boundC d σ*(mass*H) +
        boundC d σ*(mass*K) + boundC d σ*(mass*U) := by gcongr
    _ = _ := by ring

theorem boundC_pos (d : ℕ) (σ : ℝ) : 0 < boundC d σ :=
  lt_of_lt_of_le (by positivity : 0 < ((d+1:ℕ):ℝ)^2)
    (le_max_of_le_left (le_max_right _ _))

open SobolevSpace EAS.HomogeneousInterpolation AlignmentIntegrability
open scoped ENNReal
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096

/-- Component form of eq:A-second-full. The data are a.e. classes with
bounded weak derivatives. No smoothness or sign assumption is made. -/
theorem alignment_second (hs : 0 < σ) (hd : σ < (d:ℝ)+1)
    {ρ : X → ℝ} {u : X → X} {g : Fin (d+1) → X → ℝ}
    {v : Fin (d+1) → Fin (d+1) → X → ℝ}
    {w : Fin (d+1) → Fin (d+1) → Fin (d+1) → X → ℝ}
    (hi : Integrable ρ) (hm : ∀ᵐ a ∂volume, ‖ρ a‖ ≤ M)
    (hu : ∀ᵐ a ∂volume, ‖u a‖ ≤ U)
    (hr : First ρ g R) (hv : ∀ l, First (fun x => u x l) (v l) K)
    (hw : ∀ l i, First (v l i) (w l i) H) (l i j : Fin (d+1)) :
    ∃ b : X → ℝ, HasWeakDerivativeOn univ [i,j]
      (fun x => physicalAlignment σ ρ u x l) b ∧
      eLpNorm b ∞ volume ≤ ENNReal.ofReal (boundC d σ *
        ((M+(∫ y, |ρ y|))*H + K*(R:ℝ) + (∫ y, |ρ y|)*(K+U))) := by
  obtain ⟨r,hL,he⟩ := hr.rep
  have hrb := uniform_rep hL.continuous he hm
  have hir : Integrable r := hi.congr he.symm
  choose q D hq eq hqD hD using fun a => (hv a).rep_two (hw a)
  have hqb (a : Fin (d+1)) : ∀ x, |q a x| ≤ U := by
    apply uniform_rep (hq a).continuous (eq a)
    filter_upwards [hu] with x hx
    exact (PiLp.norm_apply_le (u x) a).trans hx
  have ha : alignment σ r (q l) =ᵐ[volume] (fun x => physicalAlignment σ ρ u x l) := by
    have hqall := ae_all_iff.mpr eq
    filter_upwards [hqall] with x hx
    let F (a : Fin (d+1)) (y : X) := ‖x-y‖ ^ (-σ) * (q a y - q a x) * r y
    have hiF (a : Fin (d+1)) : Integrable (F a) :=
      alignment_integrable hs.le hd hir hrb (hq a) (hqb a) x
    have hF (a : Fin (d+1)) : F a =ᵐ[volume] fun y => alignmentIntegrand σ ρ u x y a := by
      filter_upwards [he,eq a] with y hy ey
      simp only [F,alignmentIntegrand,PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul,hy,ey,hx a]
      ring
    change (∫ y, F l y) = (∫ y, alignmentIntegrand σ ρ u x y) l
    rw [eval_integral_piLp (f:=alignmentIntegrand σ ρ u x)
      (fun a => (hiF a).congr (hF a))]
    exact integral_congr_ae (hF l)
  obtain ⟨b,hb,hbb⟩ := weak_second i j hs.le hd hir hrb (hqb l) hL (hq l) (hqD l) (hD l)
  refine ⟨b,hb.congr_ae (by simpa only [domainMeasure,Measure.restrict_univ] using ha)
    Filter.EventuallyEq.rfl,?_⟩
  rw [eLpNorm_exponent_top (locallyIntegrableOn_univ.mp hb.locallyIntegrable_g).aestronglyMeasurable]
  apply eLpNormEssSup_le_of_ae_bound
  filter_upwards with x
  have heq : (∫ y, |r y|) = ∫ y, |ρ y| := integral_congr_ae (he.fun_comp abs)
  rw [heq] at hbb
  exact (hbb x).trans (rate_bound d ((abs_nonneg _).trans (hrb 0))
    ((abs_nonneg _).trans (hqb l 0)) (integral_nonneg (fun _ => abs_nonneg _)) K R H)

end
end EAS.Second
#print axioms EAS.Second.rate_bound
#print axioms EAS.Second.alignment_second


