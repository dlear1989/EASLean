import EASD.StrongQuotient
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

def BoundedLimit.DiffControl : Prop :=
  ∀ i : Fin n, ∃ C : ℝ≥0, ∀ h : ℝ, 0 < h →
    LipschitzOnWith C (fun t => ‖w.rDiff i h t‖) (Icc (0:ℝ) b.T)

theorem BoundedLimit.grad_norm_lip (hd : w.DiffControl) (i : Fin n) :
    ∃ C : ℝ≥0, LipschitzOnWith C (fun t => ‖w.rGrad i t‖) (Icc (0:ℝ) b.T) := by
  obtain ⟨C,hC⟩ := hd i
  refine ⟨C,LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_⟩
  exact le_of_tendsto ((w.rDiff_limit i x).norm.dist (w.rDiff_limit i y).norm)
    (Eventually.of_forall fun j => (hC (1/((j:ℝ)+1)) (by positivity)).dist_le_mul x hx y hy)

theorem BoundedLimit.grad_cont (hd : w.DiffControl) (i : Fin n) :
    Continuous (fun t : Icc (0:ℝ) b.T => w.rGrad i t) := by
  obtain ⟨C,hC⟩ := w.grad_norm_lip hd i
  apply mass_cont_by_norm (X:=Icc (0:ℝ) b.T) (fun t => w.rGrad i t) (fun t => liftSlab b.ht.le (slabPartial [i] p.rho) t) (fun t => w.rGrad_ae i t) _
    (continuousOn_iff_continuous_domRestrict.mp hC.continuousOn)
  intro x
  exact (lift_cont b.ht.le (p.density_limit.joint [i] (by simp))).comp
    (continuous_subtype_val.prodMk continuous_const)

theorem BoundedLimit.one_cont (hp : NonnegativeData Z) (hd : w.DiffControl) :
    Continuous (fun t : Icc (0:ℝ) b.T => w.rOne t) := by
  let D := fun t : Icc (0:ℝ) b.T => fun a => (w.rOne t).val a
  apply continuous_induced_rng.mpr
  apply (PiLp.homeomorph 1 (fun _ : DerivIndex n 1 => DerivLp n 1 univ)).symm.continuous.comp (f:=D)
  apply continuous_pi
  intro a
  rcases a.eq_baseIndex_or_eq_singleDerivIndex with rfl | ⟨i,rfl⟩
  · have hh (t : Icc (0:ℝ) b.T) : D t (baseIndex n 1) = toDomain (massClass (w.W t).1) := by
      apply Lp.ext
      simp only [domainMeasure,Measure.restrict_univ]
      unfold D BoundedLimit.rOne BoundedLimit.state
      rw [projIcc_val]
      exact ((massClass_ae _).symm.trans (toDomain_ae _).symm)
    simp_rw [hh]
    exact toDomain.continuous.comp (w.mass_continuous hp)
  · have hh (t : Icc (0:ℝ) b.T) : D t (singleDerivIndex n i) = toDomain (w.rGrad i t) := by
      apply Lp.ext
      simp only [domainMeasure,Measure.restrict_univ]
      exact ((toVolume_ae (D t (singleDerivIndex n i))).symm.trans (toDomain_ae _).symm)
    simp_rw [hh]
    exact toDomain.continuous.comp (w.grad_cont hd i)

theorem BoundedLimit.state_continuous (hp : NonnegativeData Z) (hd : w.DiffControl) :
    Continuous w.W := by
  apply Continuous.prodMk _ (w.full_velocity_continuous hp)
  apply continuous_induced_rng.mpr
  apply Continuous.prodMk
  · apply continuous_induced_rng.mpr
    have hc := continuous_subtype_val.comp (w.density_continuous hp)
    exact hc
  · apply continuous_induced_rng.mpr
    have hc := continuous_subtype_val.comp (w.one_cont hp hd)
    simp only [Function.comp_def,BoundedLimit.rOne,BoundedLimit.state,projIcc_val] at hc
    exact hc

end
end EAS.Mild
#print axioms EAS.Mild.BoundedLimit.grad_norm_lip
#print axioms EAS.Mild.BoundedLimit.grad_cont
#print axioms EAS.Mild.BoundedLimit.one_cont
#print axioms EAS.Mild.BoundedLimit.state_continuous

