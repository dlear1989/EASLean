import EASD.LifeJacobian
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

open SobolevSpace.GraphSpace.DifferenceQuotient
variable (c : EulerPath σ Z T)

omit [NeZero n] in
theorem EulerPath.grad_class_bound (a : Icc (0:ℝ) T) :
    ‖gradientClass (c.W a).1‖ ≤ c.J a := by
  unfold gradientClass EulerPath.J
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  apply ((injectAxis i).norm_compLp_le _).trans
  apply (mul_le_of_le_one_left (norm_nonneg _) (injectAxis_norm i)).trans
  unfold EulerPath.gradRow EulerPath.oneRow
  rw [c.atTime_eq a.property,toVolume.norm_map]
  unfold wholeSpaceRowCLM
  exact le_of_eq (LinearIsometry.norm_map _ _)

include hk hs hd
theorem EulerPath.initial_le_high (hp : NonnegativeData Z) (a : Icc (0:ℝ) T) :
    initialSize (c.W a) ≤ highSize (c.W a) + ‖massClass Z.1‖ + c.J a + ‖Z.2.val.1‖ := by
  obtain ⟨_,hm,hv⟩ := c.propagate hk hs hd hp a
  unfold initialSize articleSize highSize
  linarith only [hm,hv,c.grad_class_bound a]

theorem high_blowup_of_integrable (hp : NonnegativeData Z)
    (hL : IsLUB (lifetimes σ Z) L) (hi : IntegrableOn (lifeG σ Z) (Ico 0 L)) :
    Tendsto (fun t => highSize (lifeState σ Z t)) (𝓝[<] L) atTop := by
  obtain ⟨B,_,hb⟩ := finite_integral_low hk hs hd hL hp hi
  obtain ⟨U,hu⟩ := lifetimes_nonempty hk hs hd hp
  have he := hL.1 hu
  obtain ⟨d⟩ := hu
  have hl := d.positive.trans_le he
  apply tendsto_atTop.2
  intro A
  have ha := (finite_lifetime_blowup hk hs hd hp hL).eventually
    (eventually_ge_atTop (A+‖massClass Z.1‖+B+‖Z.2.val.1‖))
  filter_upwards [ha,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hl)]
    with r hr h h0
  obtain ⟨S,hs',⟨b⟩⟩ := below_lifetime hL h
  have j : r ∈ Icc (0:ℝ) S := ⟨le_of_lt h0,hs'.le⟩
  change _ ≤ initialSize (lifeState σ Z r) at hr
  rw [lifeState_eq hk hs hd b j] at hr ⊢
  have hh := b.initial_le_high hk hs hd hp ⟨r,j⟩
  change initialSize _ ≤ highSize _ + _ + b.J r + _ at hh
  linarith only [hr,hh,hb b r j,b.P_pos hk r,(b.jet_pos hk r).2]

end
end EAS.Mild
#print axioms EAS.Mild.EulerPath.grad_class_bound
#print axioms EAS.Mild.EulerPath.initial_le_high
#print axioms EAS.Mild.high_blowup_of_integrable

