import EASD.LifeVelJet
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
theorem EulerPath.jet_bounded (t : ℝ) :
    ∃ B, (∀ x, ‖c.uJet t x‖ ≤ B) ∧ (∀ x, ‖c.uJet2 t x‖ ≤ B) := by
  obtain ⟨B,_,h⟩ := vel_uniform_embedding hk
  let a := projIcc 0 T c.positive.le t
  have he := h (c.W a).2 _ (c.spaceV a) (c.velocity a)
  exact ⟨_,fun x => (he x).1,fun x => (he x).2⟩

theorem EulerPath.jet_cont : Continuous c.G ∧ Continuous c.H := by
  obtain ⟨B,h⟩ := c.jet_delta hk
  constructor
  · exact supSize_cont c.atTime_cont.snd
      (fun t => (c.jet_bounded hk t).imp fun _ h => h.1)
      (fun t s x => (h t s x).1)
  · exact supSize_cont c.atTime_cont.snd
      (fun t => (c.jet_bounded hk t).imp fun _ h => h.2)
      (fun t s x => (h t s x).2)

theorem EulerPath.jet_le (t : ℝ) (x : Pt n) :
    ‖c.uJet t x‖ ≤ c.G t ∧ ‖c.uJet2 t x‖ ≤ c.H t := by
  obtain ⟨_,h,g⟩ := c.jet_bounded hk t
  exact ⟨le_supSize h x,le_supSize g x⟩

theorem EulerPath.jet_pos (t : ℝ) : 0 ≤ c.G t ∧ 0 ≤ c.H t :=
  ⟨(norm_nonneg (c.uJet t 0)).trans (c.jet_le hk t 0).1,(norm_nonneg (c.uJet2 t 0)).trans (c.jet_le hk t 0).2⟩

end
end EAS.Mild
#print axioms EAS.Mild.EulerPath.jet_bounded
#print axioms EAS.Mild.EulerPath.jet_cont
#print axioms EAS.Mild.EulerPath.jet_le
#print axioms EAS.Mild.EulerPath.jet_pos

