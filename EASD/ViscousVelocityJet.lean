import EASD.ViscousVectorJet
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
variable {σ δ : ℝ} (hs : 0 < σ) (hd : σ < n) (hε : 0 < ε)
    (μ : Mollifier n) (hδ : 0 < δ)
    {u : Path (StateSpace n (k+1)) T} {v : Path (StateSpace n (k+1)) T}

variable {Z : StateSpace n (k+1)} {hk : (n : ℝ) < 2 * k} {hs : 0 < σ} {hd : σ < n}
  {μ : Mollifier n} (b : TimedFamily hk hs hd μ Z)

def TimedFamily.vJet (a : List (Fin n)) (i : Fin n) (j : ℕ) (z : Slab n b.T) :=
  (iteratedPartialDeriv a (fun x => (b.rep j).V x z.2) z.1) i

def TimedFamily.atV (j : ℕ) (z : Slab n b.T) : Pt n → Pt n :=
  fun x => (b.rep j).V (x+z.1) z.2

theorem TimedFamily.atV_smooth (j : ℕ) (z : Slab n b.T) :
    ContDiff ℝ (⊤ : ℕ∞) (b.atV j z) :=
  (eval_spatial (b.rep j).smoothV z.2).comp (contDiff_id.add contDiff_const)

omit [NeZero n] in
theorem shifted_v_rep (X : StateSpace n (k+1)) (a : Pt n) (g : Pt n → Pt n)
    (h : ⇑X.2.val.1 =ᵐ[volume] g) :
    ⇑(shiftState X a).2.val.1 =ᵐ[volume] (fun y => g (y+a)) :=
  (shift_ae a X.2.val.1).trans (translate_ae a h)

theorem TimedFamily.atV_rep (j : ℕ) (z : Slab n b.T) :
    ⇑(translateAt (b.U j) z).2.val.1 =ᵐ[volume] b.atV j z :=
  shifted_v_rep (b.U j z.2) z.1 (fun x => (b.rep j).V x z.2) ((b.rep j).repV z.2)

theorem TimedFamily.velocity_jet (a : List (Fin n)) (ha : a.length ≤ 2) (i : Fin n) :
    Equicontinuous (b.vJet a i) := by
  intro z
  apply Metric.equicontinuousAt_iff_right.mpr
  intro e he
  obtain ⟨d,hd,h⟩ := velocity_jet_small hk a ha (sizeLimit Z+sizeLimit Z) he
  filter_upwards [Metric.equicontinuousAt_iff_right.mp (b.joint_velocity z) d hd] with w hw j
  let U := fun p => (translateAt (b.U j) p).2
  have hb (p) : ‖U p‖ ≤ sizeLimit Z := (norm_snd_le _).trans (b.shift_cap j p)
  have hc := b.atV_smooth j z
  have hf := b.atV_smooth j w
  have hr : ⇑(U z - U w).val.1 =ᵐ[volume] b.atV j z - b.atV j w :=
    (Lp.coeFn_sub _ _).trans ((b.atV_rep j z).sub (b.atV_rep j w))
  have hp := hw j
  rw [dist_eq_norm] at hp
  have ht := h (U z - U w) (b.atV j z - b.atV j w) (hc.sub hf) hr
    ((norm_sub_le _ _).trans (add_le_add (hb z) (hb w))) hp i
  have hx (p) : iteratedPartialDeriv a (b.atV j p) 0 =
      iteratedPartialDeriv a (fun x => (b.rep j).V x p.2) p.1 := by
    exact (congrFun (partial_translate (fun x => (b.rep j).V x p.2) p.1 a) 0).trans
      (congrArg (iteratedPartialDeriv a (fun x => (b.rep j).V x p.2)) (zero_add p.1))
  have heq : iteratedPartialDeriv a (b.atV j z - b.atV j w) 0 =
      iteratedPartialDeriv a (b.atV j z) 0 - iteratedPartialDeriv a (b.atV j w) 0 :=
    congrFun (iteratedPartialDeriv_sub_of_contDiff a (hc.of_le (by simp)) (hf.of_le (by simp))) 0
  rw [dist_eq_norm]
  rw [heq,hx,hx] at ht
  exact ht

end
end EAS.Mild
#print axioms EAS.Mild.TimedFamily.atV_smooth
#print axioms EAS.Mild.shifted_v_rep
#print axioms EAS.Mild.TimedFamily.atV_rep
#print axioms EAS.Mild.TimedFamily.velocity_jet

