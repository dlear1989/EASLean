import EASD.ViscousCutoffDrift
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

def insideMass (R : ℝ) (f : Pt n → ℝ) := ∫ x, radialCutoff R x * f x

variable (p : EAS.UniformTime.Slab n k σ ε T)

include hk hs hd hε in
theorem slab_drift (he : ε ≤ 1) {M N : ℝ} (hM : p.speed 0 ≤ M) (hN : ‖p.r 0‖ ≤ N)
    (a : ℝ) (ha : a ∈ Icc 0 T) (R : ℝ) (hR : 0 < R)
    (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hgrad : ∀ x : Pt n, ‖fderiv ℝ (radialCutoff R) x‖ ≤ A)
    (hlap : ∀ x : Pt n, |PDE.laplacian (radialCutoff R) x| ≤ B) :
    |insideMass R (fun x => p.R (x,a)) - insideMass R (fun x => p.R (x,0))| ≤
      (A*M+B)*N*T := by
  have hh := p.low_bounds hk hs hd hε.le
  have hi (t) (ht : t ∈ Icc 0 T) := density_L1_representative _ _ (p.repR t ht)
  have hn (t) (ht : t ∈ Ioo 0 T) : (∫ x, p.R (x,t)) ≤ N := by
    have hc := Ioo_subset_Icc_self ht
    have hf := hh t hc
    exact (integral_congr_ae (Eventually.of_forall fun x => (abs_of_nonneg (hf.1 x)).symm)).le.trans
      ((hi t hc).2.le.trans (hf.2.1.le.trans hN))
  exact cutoff_drift (ρ := fun t x => p.R (x,t)) (u := p.u) hε.le
    ((show 0 ≤ p.speed 0 from norm_nonneg _).trans hM) ((norm_nonneg _).trans hN) he
    (p.smooth.continuous.comp continuous_swap).continuousOn p.density_rhs_continuous
    (fun t ht => (hi t ht).1) hn (fun t ht => (hh t (Ioo_subset_Icc_self ht)).1)
    (fun t ht x => (p.speed_le t (Ioo_subset_Icc_self ht) x).trans
      ((hh t (Ioo_subset_Icc_self ht)).2.2.trans hM))
    (fun t _ => p.slice_smooth t) (fun t ht => (p.space t ht).of_le (by norm_num))
    p.density a ha R hR A B hA hB hgrad hlap

end
end EAS.Mild
#print axioms EAS.Mild.slab_drift

