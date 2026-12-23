import EASD.HeatFree
import EASD.MildLocalTime
open SobolevSpace.Approximation Filter
open PDE HeatEquation.WholeSpace
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace EAS.MixedSobolev EAS.DataApproximation
open EAS.HomogeneousEmbedding EAS.HomogeneousInterpolation EAS.UniformTime
local notation "Pt" => EAS.MixedSobolev.Point
open scoped ENNReal Sobolev Topology
namespace EAS.Mild
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 650000
variable {n k m : ℕ} {t : ℝ}

variable [NeZero n] (hk : (n : ℝ) < 2 * k)

def freePath (hk : (n : ℝ) < 2 * k) (ε T : ℝ) (Z : StateSpace n k) :
    Path (StateSpace n k) T :=
  ⟨fun t => (freeDensity Z.1 (ε*t.val), freeVelocity Z.2 (ε*t.val)),
    ((freeDensity_continuous Z.1).prodMk (freeVelocity_continuous hk Z.2)).comp
      (continuous_const.mul continuous_subtype_val)⟩

theorem freePath_norm (ε T : ℝ) (Z : StateSpace n k) : ‖freePath hk ε T Z‖ ≤ ‖Z‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg Z)).mpr
  intro t
  exact max_le_max (freeDensity_norm Z.1 _) (freeVelocity_norm hk Z.2 _)

theorem freePath_initial (ε : ℝ) {T : ℝ} (hT : 0 ≤ T) (Z : StateSpace n k) :
    freePath hk ε T Z ⟨0,le_rfl,hT⟩ = Z := by
  change (freeDensity Z.1 (ε*0), freeVelocity Z.2 (ε*0)) = Z
  simp [freeDensity,freeVelocity]

theorem freePath_trace {ε T : ℝ} (hε : 0 < ε) (Z : StateSpace n k)
    (s : Icc (0 : ℝ) T) (hs : 0 < s.val) :
    ⇑(massClass (freePath hk ε T Z s).1) =ᵐ[volume] gaussianFlow (ε*s.val) (massClass Z.1) ∧
    ⇑(freePath hk ε T Z s).2.val.1 =ᵐ[volume] gaussianFlow (ε*s.val) Z.2.val.1 := by
  have ht := mul_pos hε hs
  simp only [freePath, ContinuousMap.coe_mk, freeDensity, freeVelocity, dite_eq_left ht]
  exact ⟨densityHeat_base ht _, velocityHeat_base ht _⟩

theorem solution_with_freePath {ε B A : ℝ} (K : Kernel (StateSpace n k) ε B) (hA : 0 ≤ A) :
    ∃ T : ℝ, ∃ ht : 0 < T, ∀ Z : StateSpace n k, ‖Z‖ ≤ A →
      ∃! u : Path (StateSpace n k) T, ‖u‖ ≤ 2*A ∧ K.Solves ht.le (freePath hk ε T Z) u ∧
        u ⟨0,le_rfl,ht.le⟩ = Z := by
  obtain ⟨T,ht,h⟩ := K.local_solution hA
  refine ⟨T,ht,?_⟩
  intro Z hZ
  obtain ⟨u,⟨hu,he⟩,hun⟩ := h (freePath hk ε T Z) ((freePath_norm hk ε T Z).trans hZ)
  exact ⟨u,⟨hu,he,(K.initial ht.le he).trans (freePath_initial hk ε ht.le Z)⟩,
    fun v hv => hun v ⟨hv.1,hv.2.1⟩⟩

end
end EAS.Mild
#print axioms EAS.Mild.freePath
#print axioms EAS.Mild.freePath_norm
#print axioms EAS.Mild.freePath_initial
#print axioms EAS.Mild.freePath_trace
#print axioms EAS.Mild.solution_with_freePath