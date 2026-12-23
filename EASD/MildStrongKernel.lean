import EASD.MildStrongHeat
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
theorem integral_open_eq {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (f g : ℝ → X) (ht : 0 ≤ t) (he : ∀ s ∈ Ioo (0:ℝ) t, f s = g s) :
    (∫ s in (0:ℝ)..t, f s) = ∫ s in (0:ℝ)..t, g s := by
  rw [intervalIntegral.integral_of_le ht,intervalIntegral.integral_of_le ht]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    ae_restrict_of_ae (s := Ioc 0 t) (show ∀ᵐ s : ℝ, s ≠ t by simp [ae_iff])] with s h hne
  exact he s ⟨h.1,lt_of_le_of_ne h.2 hne⟩

def SourceFor (hk0 : 0 < k) (hk : (n : ℝ) < 2 * k)
    (hs : 0 < σ) (hd : σ < n) (hε : 0 < ε)
    (u v : Path (StateSpace n k) T) : Prop :=
  ∀ s : Icc (0:ℝ) T, ∀ r : ℝ, 0 < r →
    (easKernel hk0 hk hs hd hε).op r (u s) (u s) = freeOp n k (ε*r) (v s)

theorem source_formula
    (hu : (easKernel hk0 hk hs hd hε).Solves hT (freePath hk ε T Z) u)
    (hv : SourceFor hk0 hk hs hd hε u v) (ht : t ∈ Icc (0:ℝ) T) :
    curve hT u t = freeOp n k (ε*t) Z + heatSource hT hk ε t v := by
  refine (curve_apply hT u ⟨t,ht⟩).trans ((hu ⟨t,ht⟩).trans ?_)
  refine congrArg₂ (· + ·) (freeOp_apply Z (ε*t)).symm ?_
  exact @integral_open_eq t (StateSpace n k) _ (stateNormed n k)
    (fun s => (easKernel hk0 hk hs hd hε).op (t-s) (curve hT u s) (curve hT u s))
    (fun s => freeOp n k (ε*(t-s)) (curve hT v s)) ht.1
    (fun s h => hv (projIcc 0 T hT s) (t-s) (sub_pos.mpr h.2))

theorem viscous_strong (Z : StateSpace n k)
    (hu : (easKernel hk0 hk hs hd hε).Solves hT (freePath hk ε T (mollifyState μ hδ Z)) u)
    (hv : SourceFor hk0 hk hs hd hε u v)
    (hc : ContDiff ℝ (⊤ : ℕ∞) (shiftPath v)) (ht : t ∈ Ioo (0:ℝ) T) :
    HasDerivAt (curve hT u) (curve hT v t + ε • stateLap (curve hT u t)) t :=
  mild_to_strong hT hk (mollified_orbit_smooth μ hδ hk Z) hc hε
    (fun _ hr => source_formula hT hk hk0 hs hd hε hu hv (Ioo_subset_Icc_self hr)) ht

end
end EAS.Mild
#print axioms EAS.Mild.integral_open_eq
#print axioms EAS.Mild.SourceFor
#print axioms EAS.Mild.source_formula
#print axioms EAS.Mild.viscous_strong