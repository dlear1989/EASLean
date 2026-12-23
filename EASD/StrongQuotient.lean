import EASD.StrongL1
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

open SobolevSpace.GraphSpace.DifferenceQuotient

def BoundedLimit.rOne (t : ℝ) : W^{1,1}(ℝ^n) :=
  VectorValued.scalarEquiv (w.state t).1.val.2

def BoundedLimit.rGrad (i : Fin n) (t : ℝ) : Mass n :=
  toVolume ((w.rOne t).val (singleDerivIndex n i))

def BoundedLimit.rDiff (i : Fin n) (h t : ℝ) : Mass n :=
  toVolume (differenceQuotientLp 1 i h (wkpBaseCoordinateCLM (w.rOne t)))

theorem BoundedLimit.one_base (t : ℝ) :
    baseRepresentative (w.rOne t) =ᵐ[volume] liftSlab b.ht.le p.rho t :=
  (massClass_ae (w.state t).1).symm.trans (w.density _)

theorem BoundedLimit.rGrad_ae (i : Fin n) (t : ℝ) :
    ⇑(w.rGrad i t) =ᵐ[volume] liftSlab b.ht.le (slabPartial [i] p.rho) t :=
  by
  have hc : ContDiff ℝ 1 (liftSlab b.ht.le p.rho t) :=
    p.density_limit.regular (projIcc 0 b.T b.ht.le t)
  have he := first_ae (m:=0) (w.rOne t) i hc (w.one_base t)
  have hh : ⇑((w.rOne t).val (singleDerivIndex n i)) =ᵐ[volume] _ := he
  unfold BoundedLimit.rGrad
  exact (toVolume_ae _).trans hh

def LocalExtraction.quot (i : Fin n) (h t : ℝ) (x : Pt n) :=
  h⁻¹ * (liftSlab b.ht.le p.rho t (x + coordinateStep i h) - liftSlab b.ht.le p.rho t x)

theorem BoundedLimit.rDiff_ae (i : Fin n) (h t : ℝ) :
    ⇑(w.rDiff i h t) =ᵐ[volume] p.quot i h t := by
  refine (toVolume_ae _).trans ((differenceQuotientLp_apply_ae 1 i h
    (wkpBaseCoordinateCLM (w.rOne t))).trans ?_)
  filter_upwards [translate_ae (coordinateStep i h) (w.one_base t),w.one_base t] with x hx hy
  exact congrArg (h⁻¹ * ·) (congrArg₂ (· - ·) hx hy)

theorem BoundedLimit.rGrad_cap (i : Fin n) (t : ℝ) : ‖w.rGrad i t‖ ≤ limitCap Z := by
  rw [BoundedLimit.rGrad,toVolume.norm_map]
  apply (wkpCoordinateCLM_norm_le _ (w.rOne t)).trans
  exact (norm_snd_le _).trans ((norm_fst_le (w.state t)).trans (w.bound _))

theorem BoundedLimit.rDiff_cap (i : Fin n) {h : ℝ} (hh : h ≠ 0) (t : ℝ) :
    ‖w.rDiff i h t‖ ≤ limitCap Z := by
  have ha := w.rGrad_cap i t
  rw [BoundedLimit.rGrad,toVolume.norm_map] at ha
  rw [BoundedLimit.rDiff,toVolume.norm_map]
  exact (norm_differenceQuotientLp_base_le_deriv_of_ne_top 1 (by simp) i hh (w.rOne t)).trans ha

theorem BoundedLimit.rDiff_limit (i : Fin n) (t : ℝ) :
    Tendsto (fun j : ℕ => w.rDiff i (1/((j:ℝ)+1)) t) atTop (𝓝 (w.rGrad i t)) :=
  (toVolume.continuous.tendsto _).comp
    (tendsto_differenceQuotientLp_base_of_ne_top 1 (by simp) i (w.rOne t) _
      tendsto_one_div_add_atTop_nhds_zero_nat (fun j => by positivity))

end
end EAS.Mild
#print axioms EAS.Mild.BoundedLimit.one_base
#print axioms EAS.Mild.BoundedLimit.rGrad_ae
#print axioms EAS.Mild.BoundedLimit.rDiff_ae
#print axioms EAS.Mild.BoundedLimit.rGrad_cap
#print axioms EAS.Mild.BoundedLimit.rDiff_cap
#print axioms EAS.Mild.BoundedLimit.rDiff_limit

