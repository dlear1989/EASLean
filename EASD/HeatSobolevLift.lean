import EASD.HeatDomain
open MeasureTheory EAS.MixedSobolev HeatEquation.WholeSpace Filter
open SobolevSpace SobolevSpace.GraphSpace SobolevSpace.VectorValued PDE
open scoped ENNReal Sobolev
local notation "Pt" => EAS.MixedSobolev.Point
namespace EAS.Mild
noncomputable section
variable {n m : ℕ} {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {t : ℝ}

variable {L : HeatLp n p F →L[ℝ] HeatLp n p G}

def sobolevMapLinear (m : ℕ) (h : PreservesWeak L) :
    W^{m,p}(ℝ^n; F) →ₗ[ℝ] W^{m,p}(ℝ^n; G) where
  toFun U := ⟨WithLp.toLp p (fun a => domainOp L (U.val a)),
    fun a => domainOp_weak h (U.property a)⟩
  map_add' U V := by
    apply Subtype.ext
    apply PiLp.ext
    intro a
    exact map_add (domainOp L) (U.val a) (V.val a)
  map_smul' c U := by
    apply Subtype.ext
    apply PiLp.ext
    intro a
    exact map_smul (domainOp L) c (U.val a)

theorem sobolevMap_bound (h : PreservesWeak L) (U : W^{m,p}(ℝ^n; F)) :
    ‖sobolevMapLinear m h U‖ ≤ ‖L‖ * ‖U‖ := by
  change ‖(sobolevMapLinear m h U).val‖ ≤ ‖L‖ * ‖U.val‖
  rw [← Real.norm_of_nonneg (norm_nonneg L), ← norm_smul]
  apply PiLp.norm_mono
  intro a
  change ‖domainOp L (U.val a)‖ ≤ ‖‖L‖ • U.val a‖
  rw [norm_smul, Real.norm_of_nonneg (norm_nonneg L)]
  exact domainOp_bound L _

def sobolevMap (m : ℕ) (h : PreservesWeak L) :
    W^{m,p}(ℝ^n; F) →L[ℝ] W^{m,p}(ℝ^n; G) :=
  (sobolevMapLinear m h).mkContinuous ‖L‖ (sobolevMap_bound h)

theorem sobolevMap_norm (m : ℕ) (h : PreservesWeak L) : ‖sobolevMap m h‖ ≤ ‖L‖ :=
  ContinuousLinearMap.opNorm_le_bound _ L.opNorm_nonneg (sobolevMap_bound h)

theorem sobolevMap_ae (h : PreservesWeak L) (U : W^{m,p}(ℝ^n; F)) (a : DerivIndex n m) :
    ⇑((sobolevMap m h U).val a) =ᵐ[volume] L (toVolume (U.val a)) :=
  toDomain_ae _

end
end EAS.Mild
#print axioms EAS.Mild.sobolevMapLinear
#print axioms EAS.Mild.sobolevMap_bound
#print axioms EAS.Mild.sobolevMap
#print axioms EAS.Mild.sobolevMap_norm
#print axioms EAS.Mild.sobolevMap_ae