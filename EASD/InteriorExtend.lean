import EASD.InteriorForce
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

open scoped BoundedContinuousFunction
variable (c : InteriorPath σ Z T)

include hk hs hd
theorem InteriorPath.extend :
    ∃ b : EulerPath σ Z T, b.W = c.W ∧
      ∀ s ∈ Icc (0:ℝ) T, b.rho s = c.rho s ∧ b.vel s = c.vel s := by
  obtain ⟨hr,hv,hdR,hdV⟩ := c.joint hk
  have hdv : Continuous (fun p : ℝ × Pt n => PDE.divergence (c.V p.1) p.2) := by
    apply (densityTraceCLM.continuous.comp hdV).congr
    intro p
    exact (density_divergence_eq_trace _ _ ((c.reg p.1).2.differentiable (by norm_num) p.2)).symm
  have hR : Continuous (rhoRate c.R c.V).uncurry :=
    (hdR.clm_apply hv).neg.sub (hr.mul hdv)
  have hV : Continuous (velRate σ c.R c.V).uncurry :=
    (hdV.clm_apply hv).neg.add (c.force_joint hk hs hd)
  refine ⟨⟨c.positive,c.W,c.R,c.V,c.initial,fun s => (c.reps s).1,fun s => (c.reps s).2,
    fun s => (c.reg s).1,fun s => (c.reg s).2,hr,hv,hR,?_⟩,rfl,?_⟩
  · exact c.interior.closed hr hv hR hV
  · intro s j
    change c.R s = c.rho s ∧ c.V s = c.vel s
    unfold InteriorPath.R InteriorPath.V
    rw [pin_eq c.positive.le j]
    exact ⟨rfl,rfl⟩

theorem InteriorPath.agrees (j : t ∈ Icc (0:ℝ) T) :
    t ∈ live σ Z ∧ lifeState σ Z t = c.W ⟨t,j⟩ ∧
      lifeRho σ Z t = c.rho t ∧ lifeVel σ Z t = c.vel t := by
  obtain ⟨b,hb,h⟩ := c.extend hk hs hd
  refine ⟨⟨T,⟨b⟩,j⟩,(lifeState_eq hk hs hd b j).trans (congrFun (congrArg
    (fun W : Path (StateSpace n (k+1)) T => ⇑W) hb) ⟨t,j⟩),?_⟩
  have he := life_fields_eq hk hs hd b j
  exact ⟨he.1.trans (h t j).1,he.2.trans (h t j).2⟩

end
end EAS.Mild
#print axioms EAS.Mild.InteriorPath.extend
#print axioms EAS.Mild.InteriorPath.agrees

