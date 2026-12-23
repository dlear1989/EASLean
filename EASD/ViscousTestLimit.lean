import EASD.ViscousWeakIdentification
import EASD.MildDerivativePath
import EASD.NearRepresentatives
open SobolevSpace.Approximation Filter
open PDE HeatEquation.WholeSpace
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace EAS.MixedSobolev EAS.DataApproximation
open EAS.HomogeneousEmbedding EAS.HomogeneousInterpolation EAS.UniformTime
local notation "Pt" => EAS.MixedSobolev.Point
open scoped ENNReal Sobolev Topology
namespace EAS.Mild
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1100000
variable {n k m : ℕ} {t : ℝ}
open scoped Convolution

attribute [local instance] stateNormed
local instance (n k : ℕ) (T : ℝ) : NormedSpace ℝ (Path (StateSpace n k) T) :=
  @pathNormed (StateSpace n k) _ (stateNormed n k) T
variable {T ε : ℝ} (hT : 0 ≤ T) 
variable {u : Path (StateSpace n k) T}
variable {Z W : StateSpace n k}

def liftSlab {F : Type*} (hT : 0 ≤ T) (f : Slab n T → F) (s : ℝ) (x : Pt n) :=
  f (slabAt hT x s)

theorem lift_cont {F : Type*} [TopologicalSpace F] {f : Slab n T → F} (hc : Continuous f) :
    Continuous (liftSlab hT f).uncurry :=
  hc.comp (continuous_snd.prodMk (continuous_projIcc.comp continuous_fst))

theorem test_uniform {f : ℕ → Slab n T → ℝ} {g : Slab n T → ℝ}
    (h : JointLimit f g) (hf : ∀ j s, Continuous (fun x => f j (x,s)))
    {ζ : Pt n → ℝ} (hc : Continuous ζ) (hz : HasCompactSupport ζ) :
    TendstoUniformlyOn (fun j => tested ζ (liftSlab hT (f j))) (tested ζ (liftSlab hT g))
      atTop (Ioo 0 T) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro e he
  let A := ∫ x, ‖ζ x‖
  have ha : 0 ≤ A := integral_nonneg (fun _ => norm_nonneg _)
  let d := e/(A+1)
  have hd : 0 < d := by unfold d; positivity
  have hl : A*d < e := by
    have hh : (A+1)*d = e := mul_div_cancel₀ _ (by positivity)
    linarith
  have hK : IsCompact (tsupport ζ ×ˢ (univ : Set (Icc (0:ℝ) T))) :=
    IsCompact.prod hz isCompact_univ
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (h.conv _ hK) d hd] with j hj t _
  let s := projIcc 0 T hT t
  have cg : Continuous (liftSlab hT g t) := h.cont.comp (continuous_id.prodMk continuous_const)
  have cf : Continuous (liftSlab hT (f j) t) := hf j s
  rw [dist_eq_norm,tested,tested,← integral_sub (density_cutoff_mul_integrable hc cg hz)
    (density_cutoff_mul_integrable hc cf hz)]
  apply lt_of_le_of_lt _ hl
  have hi := (hc.integrable_of_hasCompactSupport (μ:=volume) hz).norm.mul_const d
  refine (norm_integral_le_of_norm_le hi ?_).trans_eq (integral_mul_const _ _)
  refine Eventually.of_forall fun x => ?_
  rw [← mul_sub,norm_mul]
  by_cases hx : x ∈ tsupport ζ
  · exact mul_le_mul_of_nonneg_left ((dist_eq_norm _ _).symm.le.trans
      (hj (x,s) ⟨hx,mem_univ _⟩).le) (norm_nonneg _)
  simp [image_eq_zero_of_notMem_tsupport hx]

end
end EAS.Mild
#print axioms EAS.Mild.lift_cont
#print axioms EAS.Mild.test_uniform

