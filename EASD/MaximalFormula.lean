import EASD.MaximalTransport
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

include hk hs hd
theorem maximal_flow_formula (j : t ∈ live σ Z) (x : Pt n) :
    lifeRho σ Z t (lifeFlow σ Z t x) = lifeRho σ Z 0 x *
      Real.exp (-(∫ s in (0:ℝ)..t, PDE.divergence (lifeVel σ Z s) (lifeFlow σ Z s x))) := by
  obtain ⟨U,⟨b⟩,a⟩ := j
  have j0 := left_mem_Icc.mpr b.positive.le
  obtain ⟨h0,h⟩ := (maximal_flow_compact hk hs hd b).1 x
  have he := b.density_curve hk (fun s => lifeFlow σ Z s x)
    (fun s i => (h s i).continuousWithinAt) h a
  change lifeFlow σ Z 0 x = x at h0
  rw [h0] at he
  rw [(life_fields_eq hk hs hd b a).1,(life_fields_eq hk hs hd b j0).1,he]
  congr 3
  apply intervalIntegral.integral_congr
  intro s i
  rw [uIcc_of_le a.1] at i
  have e := (life_fields_eq hk hs hd b (show s ∈ Icc (0:ℝ) U from
    ⟨i.1,i.2.trans a.2⟩)).2
  exact congrArg (fun v => PDE.divergence v (lifeFlow σ Z s x)) e.symm

theorem maximal_flow_onto (j : t ∈ live σ Z) : Function.Surjective (lifeFlow σ Z t) := by
  obtain ⟨U,⟨b⟩,a⟩ := j
  exact (maximal_flow_compact hk hs hd b).2 t a

theorem maximal_flow_initial (hp : NonnegativeData Z) (x : Pt n) : lifeFlow σ Z 0 x = x := by
  obtain ⟨U,⟨b⟩⟩ := lifetimes_nonempty hk hs hd hp
  exact ((maximal_flow_compact hk hs hd b).1 x).1

end
end EAS.Mild
#print axioms EAS.Mild.maximal_flow_formula
#print axioms EAS.Mild.maximal_flow_onto
#print axioms EAS.Mild.maximal_flow_initial

