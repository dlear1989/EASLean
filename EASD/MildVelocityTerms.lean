import EASD.MildAdvectionTest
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
variable {T ε : ℝ} (hT : 0 ≤ T) [NeZero n] (hk : (n : ℝ) < 2 * k)
variable {u : Path (StateSpace n k) T}
variable {Z W : StateSpace n k}
variable {σ δ : ℝ} (hk0 : 0 < k) (hs : 0 < σ) (hd : σ < n) (hε : 0 < ε)
    (μ : Mollifier n) (hδ : 0 < δ) {v : Path (StateSpace n k) T}


omit [NeZero n] in
theorem test_path_sum {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (M : X →L[ℝ] ℝ) (f : Fin n → Path X T) (s : Icc (0:ℝ) T) :
    M ((∑ i, f i) s) = ∑ i, M (f i s) := by rw [ContinuousMap.sum_apply,map_sum]

include hk in
theorem test_state_lap (hu : ContDiff ℝ (⊤ : ℕ∞) (shiftPath u))
    (q : Spatial u) (s : Icc (0:ℝ) T) (l : Fin n) (φ : Test n) :
    testState n k l φ (stateLap (u s)) = lapTestU (u s).2 l φ := by
  rw [← pathLap_apply hu]
  change testState n k l φ ((∑ i, derivativePath u [i,i]) s) = _
  refine (@test_path_sum n T (StateSpace n k) _ (stateNormed n k) (testState n k l φ) (fun i => derivativePath u [i,i]) s).trans ?_
  exact Finset.sum_congr rfl fun i _ => second_test hk hu q s l i φ

theorem test_force (X : StateSpace n k) (l : Fin n) (φ : Test n) :
    testState n k l φ (stateAlign hk0 hk hs hd X X) =
      alignmentTest σ X.2 (densityHGraphCLM X.1) l φ :=
  alignmentTest_eq X.2 (forceCLM hk0 hk hs hd X.1 X.2) (densityHGraphCLM X.1)
    ((forceCLM_ae hk0 hk hs hd X.1 X.2).trans
      (physicalAlignment_congr (mass_base X.1) EventuallyEq.rfl)) l φ

theorem test_source (hu : ContDiff ℝ (⊤ : ℕ∞) (shiftPath u))
    (q : Spatial u) (s : Icc (0:ℝ) T) (l : Fin n) (φ : Test n) :
    testState n k l φ (easSource hk0 hk hs hd μ u s) =
      alignmentTest σ (u s).2 (densityHGraphCLM (u s).1) l φ - advTest hk (u s).2 l φ := by
  have ha := advect_test hk (u s).2 (advectSource hk μ u s).2
    (eval_spatial q.smoothV s) (q.repV s) (advectSource_ae hk μ hu q s) l φ
  have hh := map_add (testState n k l φ) (stateAlign hk0 hk hs hd (u s) (u s))
    (advectSource hk μ u s)
  have he := test_force hk hk0 hs hd (u s) l φ
  exact hh.trans ((congrArg₂ (· + ·) he ha).trans (sub_eq_add_neg _ _).symm)

end
end EAS.Mild
#print axioms EAS.Mild.test_state_lap
#print axioms EAS.Mild.test_path_sum
#print axioms EAS.Mild.test_force
#print axioms EAS.Mild.test_source

