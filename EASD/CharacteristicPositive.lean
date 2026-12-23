import EASD.CharacteristicDensity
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

open scoped NNReal
variable {T : ℝ}

variable [NeZero n] {σ S L : ℝ} {Z : StateSpace n (k+1)}
    (hk : (n : ℝ) < 2 * k) (hs : 0 < σ) (hd : σ < n)

variable (c : EulerPath σ Z T)
include hk
theorem EulerPath.transport_flow :
    ∃ X : ℝ → Pt n → Pt n,
      (∀ a, X 0 a = a) ∧ (∀ a, ContinuousOn (fun s => X s a) (Icc 0 T)) ∧
      (∀ a s, s ∈ Icc 0 T → HasDerivWithinAt (fun r => X r a) (c.vel s (X s a)) (Icc 0 T) s) ∧
      (∀ t ∈ Icc 0 T, Function.Surjective (X t)) ∧
      ∀ a t, t ∈ Icc 0 T → c.rho t (X t a) = c.rho 0 a *
        Real.exp (-(∫ s in (0:ℝ)..t, PDE.divergence (c.vel s) (X s a))) := by
  obtain ⟨A,hA⟩ := c.vel_bounds hk
  have ha (s) (j : s ∈ Icc (0:ℝ) T) : LipschitzWith A (c.vel s) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    simpa only [dist_eq_norm] using (hA s j x y).1
  obtain ⟨X,h0,hc,hd,ho⟩ := exists_flow_onto (U:=‖c.W‖₊) c.positive.le c.vel ha
    (fun x => (c.uc.comp (continuous_id.prodMk continuous_const)).continuousOn) c.speed
  refine ⟨X,h0,hc,hd,ho,?_⟩
  intro a t j
  simpa only [h0] using c.density_curve hk (fun s => X s a) (hc a) (hd a) j

theorem EulerPath.strict_density (hp : ∀ a, 0 < c.rho 0 a)
    (j : t ∈ Icc (0:ℝ) T) (x : Pt n) : 0 < c.rho t x := by
  obtain ⟨X,_,_,_,ho,h⟩ := c.transport_flow hk
  obtain ⟨y,rfl⟩ := ho t j x
  rw [h y t j]
  exact mul_pos (hp _) (Real.exp_pos _)

include hs hd in
theorem maximal_strict_density (hp : ∀ a, 0 < lifeRho σ Z 0 a)
    (j : t ∈ live σ Z) (x : Pt n) : 0 < lifeRho σ Z t x := by
  obtain ⟨U,⟨b⟩,a⟩ := j
  rw [(life_fields_eq hk hs hd b a).1]
  rw [(life_fields_eq hk hs hd b (left_mem_Icc.mpr b.positive.le)).1] at hp
  exact b.strict_density hk hp a x

end
end EAS.Mild
#print axioms EAS.Mild.EulerPath.transport_flow
#print axioms EAS.Mild.EulerPath.strict_density
#print axioms EAS.Mild.maximal_strict_density

