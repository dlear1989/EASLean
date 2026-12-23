import EASD.ViscousCompatible
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace EAS.Mild
noncomputable section
variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
variable {ε B C : ℝ} (K : Kernel X ε B) (L : Kernel Y ε C)
    (P : X →L[ℝ] Z) (Q : Y →L[ℝ] Z)

theorem common_local (hc : Compatible K L P Q)
    (f : ∀ T, Path X T) (g : ∀ T, Path Y T)
    (a b : ℝ) (hf : ∀ T, ‖f T‖ ≤ a) (hg : ∀ T, ‖g T‖ ≤ b)
    (he : ∀ T, Related P Q (f T) (g T)) :
    ∃ T : ℝ, ∃ ht : 0 < T, ∃ (u : Path X T) (v : Path Y T),
      K.Solves ht.le (f T) u ∧ L.Solves ht.le (g T) v ∧
      ∀ t, P (u t) = Q (v t) := by
  let M := max a b
  have hM : 0 ≤ M := ((norm_nonneg _).trans (hf 0)).trans (le_max_left _ _)
  obtain ⟨T,ht,h1,h2⟩ := paired_time K L hM
  have ha : a ≤ 2*M/2 := by linarith [show a ≤ M from le_max_left _ _]
  have hb : b ≤ 2*M/2 := by linarith [show b ≤ M from le_max_right _ _]
  obtain ⟨u,v,_,_,hu,hv,hev⟩ := related_solutions K L P Q ht.le hc
    (by positivity : 0 ≤ 2*M) ((hf T).trans ha) ((hg T).trans hb) (he T) h1 h2
  exact ⟨T,ht,u,v,hu,hv,hev⟩

end
end EAS.Mild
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




variable [NeZero n] (hk : (n : ℝ) < 2 * k) (hm : (n : ℝ) < 2 * m)
variable {σ ε : ℝ} (hk0 : 0 < k) (hm0 : 0 < m) (hs : 0 < σ) (hd : σ < n) (hε : 0 < ε)

theorem viscous_pair {Z : StateSpace n k} {W : StateSpace n m}
    (h : observe n k Z = observe n m W) :
    ∃ T : ℝ, ∃ ht : 0 < T, ∃ (u : Path (StateSpace n k) T) (v : Path (StateSpace n m) T),
      (easKernel hk0 hk hs hd hε).Solves ht.le (freePath hk ε T Z) u ∧
      (easKernel hm0 hm hs hd hε).Solves ht.le (freePath hm ε T W) v ∧
      ∀ t, observe n k (u t) = observe n m (v t) :=
  common_local (easKernel hk0 hk hs hd hε) (easKernel hm0 hm hs hd hε)
    (observe n k) (observe n m) (eas_compatible hk hm hk0 hm0 hs hd hε)
    (fun T => freePath hk ε T Z) (fun T => freePath hm ε T W) ‖Z‖ ‖W‖
    (fun T => freePath_norm hk ε T Z) (fun T => freePath_norm hm ε T W)
    (free_related hk hm h ε)

end
end EAS.Mild
#print axioms EAS.Mild.common_local
#print axioms EAS.Mild.viscous_pair