import EASD.PhysicalAlignmentHigh
import PDE.Analysis.Integration.Convolution.Young
open MeasureTheory Filter
open scoped ENNReal
namespace EAS.HomogeneousInterpolation
noncomputable section
variable {n : ℕ} [NeZero n] {σ : ℝ}

def baseCap (n : ℕ) (σ V : ℝ) (M : ℝ≥0∞) :=
  ‖2*V‖ₑ * (eLpNorm (smoothNear (n:=n) σ) 1 volume * M +
    eLpNorm (smoothFar (n:=n) σ) 2 volume * M)

theorem baseCap_finite (hs : 0 < σ) (hd : σ < n) (ht : (n:ℝ) < 2*σ)
    (V : ℝ) {M : ℝ≥0∞} (hm : M < ⊤) : baseCap n σ V M < ⊤ := by
  have hn := (memLp_one_iff_integrable.mpr (smoothNear_integrable hs.le hd).1).eLpNorm_lt_top
  have hf : MemLp (smoothFar (n:=n) σ) 2 volume :=
    far_derivative_L2 [] (by simpa using ht)
  exact ENNReal.mul_lt_top (by exact eNorm_lt_top) (ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top hn hm, ENNReal.mul_lt_top hf.eLpNorm_lt_top hm⟩)

theorem alignment_base_bound (hs : 0 < σ) (hd : σ < n)
    {ρ : Point n → ℝ} {u : Point n → Point n} {B V : ℝ} {M : ℝ≥0∞}
    (hi : Integrable ρ) (hr : Continuous ρ) (hb : ∀ x, ‖ρ x‖ ≤ B)
    (hu : Continuous u) (hv : ∀ x, ‖u x‖ ≤ V)
    (ha : Continuous (physicalAlignment σ ρ u))
    (h1 : eLpNorm ρ 1 volume ≤ M) (h2 : eLpNorm ρ 2 volume ≤ M) :
    eLpNorm (physicalAlignment σ ρ u) 2 volume ≤ baseCap n σ V M := by
  let G := fun (K : Point n → ℝ) x => ∫ y, ‖K (x-y)‖ * ‖ρ y‖
  let N := smoothNear (n:=n) σ
  let F := smoothFar (n:=n) σ
  have hN : Measurable N := smoothNear_measurable σ
  have hF : Measurable F := (far_smooth σ).continuous.measurable
  have yn : eLpNorm (G N) 2 volume ≤ eLpNorm N 1 volume * M := by
    have e := eLpNorm_integral_convolution_le (volume : Measure (Point n))
      (p:=1) (q:=2) (r:=2) (by norm_num) (by norm_num) (by norm_num) le_rfl
      (by norm_num) hN.norm hr.measurable.norm
    rw [eLpNorm_norm _ hN.aestronglyMeasurable,eLpNorm_norm _ hr.aestronglyMeasurable] at e
    norm_num at e
    exact e.trans (mul_le_mul_right h2 _)
  have yf : eLpNorm (G F) 2 volume ≤ eLpNorm F 2 volume * M := by
    have e := eLpNorm_integral_convolution_le (volume : Measure (Point n))
      (p:=2) (q:=1) (r:=2) (by norm_num) (by norm_num) le_rfl (by norm_num)
      (by norm_num) hF.norm hr.measurable.norm
    rw [eLpNorm_norm _ hF.aestronglyMeasurable,eLpNorm_norm _ hr.aestronglyMeasurable] at e
    norm_num at e
    exact e.trans (mul_le_mul_right h1 _)
  have hv0 := (norm_nonneg _).trans (hv 0)
  have aux (K : Point n → ℝ) (x : Point n)
      (hk : Integrable (fun y => ‖K (x-y)‖ * ‖ρ y‖) volume) :
      ‖∫ y, kernelForce K ρ u x y‖ ≤ 2*V * G K x := by
    unfold G
    rw [← integral_const_mul]
    apply norm_integral_le_of_norm_le (hk.const_mul _)
    filter_upwards with y
    rw [kernelForce,norm_smul,norm_mul,mul_comm (2*V)]
    exact mul_le_mul_of_nonneg_left (by linarith [norm_sub_le (u y) (u x),hv x,hv y]) (by positivity)
  have h : ∀ x, ‖physicalAlignment σ ρ u x‖ ≤ ((2*V) • (G N + G F)) x := by
    intro x
    have hn := ((smoothNear_integrable hs.le hd).1.norm.comp_sub_left x).mul_bdd
      hr.norm.aestronglyMeasurable (Eventually.of_forall fun y => by simpa using hb y)
    have hf := hi.norm.bdd_mul ((hF.comp (measurable_const.sub measurable_id)).norm.aestronglyMeasurable)
      (Eventually.of_forall fun y => by simpa using smoothFar_bound hs.le (x-y))
    unfold physicalAlignment
    rw [(physical_alignment_split hs hd hi (fun y => by simpa using hb y) hu hv x).2,
      Pi.smul_apply,Pi.add_apply,smul_eq_mul,mul_add]
    exact (norm_add_le _ _).trans (add_le_add (aux N x hn) (aux F x hf))
  apply (eLpNorm_mono_real ha.aestronglyMeasurable h).trans
  rw [eLpNorm_const_smul]
  exact mul_le_mul_right ((eLpNorm_add_le (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans (add_le_add yn yf)) _
end
end EAS.HomogeneousInterpolation
#print axioms EAS.HomogeneousInterpolation.baseCap_finite
#print axioms EAS.HomogeneousInterpolation.alignment_base_bound
