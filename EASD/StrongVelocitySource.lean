import EASD.StrongAdvection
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

variable {b : TimedFamily hk hs hd μ Z} (p : LocalExtraction b)

variable {p : LocalExtraction b} (w : BoundedLimit p)
open scoped NNReal
open SobolevSpace.VectorValued
variable (hk0 : 0 < k) (hm : (n : ℝ) < 2 * k)

theorem velocity_source_cap {M : ℝ} (hM : 0 ≤ M) :
    ∃ B : ℝ, ∀ U F : VField n k, ‖U‖ ≤ M → ∀ i : VelocityIndex n k,
      ‖velocityRowSource hk0 hm U F i‖ ≤ ‖F‖ + B := by
  obtain ⟨J,hJ,hj⟩ := jacobian_bound hm
  obtain ⟨C,hC,hc⟩ := weak_velocity_commutator_energy hk0 hm
  let L := Real.sqrt (Fintype.card (Fin (k+1) → Fin n) : ℝ) * M
  have hL : 0 ≤ L := by unfold L; positivity
  refine ⟨C*(J*(M+L))*L,fun U F hu i => ?_⟩
  have he : topWordEnergy U ≤ L := topWordEnergy_le_uniform U hM
    (fun a => (norm_le_pi_norm _ a).trans ((norm_snd_le _).trans hu))
  have hh : weakJacobianSize hm U ≤ J*(M+L) := (hj U).trans
    (mul_le_mul_of_nonneg_left (add_le_add ((norm_fst_le _).trans hu) he) hJ)
  apply (velocityRow_le _ _).trans
  apply (norm_sub_le _ _).trans
  apply add_le_add ((norm_le_pi_norm _ i.1).trans (norm_snd_le _))
  apply (Finset.single_le_sum (f:=fun a => ‖vectorWeakTransportRemainder hk0 hm a U U‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_univ i.1)).trans
  exact (hc U).trans (mul_le_mul (mul_le_mul_of_nonneg_left hh hC) he
    (Real.sqrt_nonneg _) (by positivity))

def BoundedLimit.forceU (t : ℝ) := forceCLM (Nat.succ_pos k) (orderBound hk) hs hd
  (w.state t).1 (w.state t).2

def BoundedLimit.uSource (a : Fin (k+2) → Fin n) (i : Fin n) (t : ℝ) :=
  velocityRowSource (Nat.succ_pos k) (orderBound hk) (w.state t).2 (w.forceU t) (a,i)

theorem bilinear_cap {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [NormedSpace ℝ X] [NormedSpace ℝ Y] (L : X →L[ℝ] Y →L[ℝ] Y)
    {M : ℝ} (hM : 0 ≤ M) : ∃ C : ℝ, ∀ x y, ‖x‖ ≤ M → ‖y‖ ≤ M → ‖L x y‖ ≤ C :=
  ⟨‖L‖ * M * M,fun x y hx hy => (L.le_opNorm₂ x y).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left hx L.opNorm_nonneg) hy (norm_nonneg _)
      (mul_nonneg L.opNorm_nonneg hM))⟩

theorem BoundedLimit.uSource_cap (a : Fin (k+2) → Fin n) (i : Fin n) :
    ∃ B : ℝ, ∀ t, ‖w.uSource a i t‖ ≤ B := by
  have hM : 0 ≤ limitCap Z := (norm_nonneg _).trans (w.rH_bound 0)
  obtain ⟨B,hB⟩ := velocity_source_cap (Nat.succ_pos k) (orderBound hk) hM
  let L := forceCLM (Nat.succ_pos k) (orderBound hk) hs hd
  obtain ⟨C,hC⟩ := @bilinear_cap (DensitySpace n (k+1)) (VField n (k+1)) _ _
    (Submodule.normedSpace (densityGraph n (k+1))) (Submodule.normedSpace _) L _ hM
  refine ⟨C+B,fun t => ?_⟩
  have hu := (norm_snd_le (w.state t)).trans (w.bound _)
  have hr := (norm_fst_le (w.state t)).trans (w.bound _)
  apply (hB _ (w.forceU t) hu (a,i)).trans
  apply add_le_add_left
  exact hC _ _ hr hu

end
end EAS.Mild
#print axioms EAS.Mild.velocity_source_cap
#print axioms EAS.Mild.BoundedLimit.uSource_cap
#print axioms EAS.Mild.bilinear_cap

