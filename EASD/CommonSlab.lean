import EASD.CommonEndpoints
open PDE
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace EAS.MixedSobolev EAS.DataApproximation
open EAS.HomogeneousEmbedding EAS.HomogeneousInterpolation
local notation "Pt" => EAS.MixedSobolev.Point
open scoped Gradient Laplacian ENNReal Sobolev Topology
namespace EAS.UniformTime
noncomputable section
variable {n k : ℕ} [NeZero n] {T ε σ : ℝ}

/-- Compatible classical and Sobolev representatives on a compact time slab.
No energy, gradient bound, positivity at positive times or mass estimate
is part of this interface. The additional weak equations are separated. -/
structure Slab (n k : ℕ) [NeZero n] (σ ε T : ℝ) where
  U : ℝ → Flow n k
  S : ℝ → W^{k+1,2}(ℝ^n)
  r : ℝ → Mass n
  g : ℝ → Grad n
  R : Pt n × ℝ → ℝ
  u : ℝ → Pt n → Pt n
  cu : ContinuousOn U (Icc 0 T)
  cs : ContinuousOn S (Icc 0 T)
  cr : ContinuousOn r (Icc 0 T)
  cg : ContinuousOn g (Icc 0 T)
  smooth : ContDiff ℝ 3 R
  joint : ContinuousOn u.uncurry (Icc 0 T ×ˢ univ)
  space : ∀ t ∈ Ioo 0 T, ContDiff ℝ 2 (u t)
  repU : ∀ t ∈ Icc 0 T, ((U t).val.1 : Pt n → Pt n) =ᵐ[volume] u t
  repR : ∀ t ∈ Icc 0 T, (r t : Pt n → ℝ) =ᵐ[volume] (fun x => R (x,t))
  repS : ∀ t ∈ Icc 0 T, (r t : Pt n → ℝ) =ᵐ[volume] baseRepresentative (S t)
  repG : ∀ t ∈ Ioo 0 T, (g t : Pt n → Pt n) =ᵐ[volume] gradient (fun x => R (x,t))
  initial : ∀ x, 0 ≤ R (x,0)
  density : ∀ t ∈ Ioo 0 T, ∀ x, HasDerivAt (fun s => R (x,s))
    (densityScalarEvolution ε (fun y => R (y,t)) (u t) (PDE.divergence (u t)) x) t
  velocity : ∀ t ∈ Ioo 0 T, ∀ x, HasDerivAt (fun s => u s x)
    (ε • Δ (u t) x - fderiv ℝ (u t) x (u t x) +
      physicalAlignment σ (fun y => R (y,t)) (u t) x) t

namespace Slab
variable (p : Slab n k σ ε T)

def speed (t : ℝ) := ‖(p.U t).val.1‖
def high (t : ℝ) := p.speed t + topWordEnergy (p.U t)
def total (t : ℝ) := size (p.U t) (p.S t) (p.r t) (p.g t)

theorem speed_continuous : ContinuousOn p.speed (Icc 0 T) :=
  ((continuous_fst.comp continuous_subtype_val).comp_continuousOn p.cu).norm

theorem high_continuous : ContinuousOn p.high (Icc 0 T) :=
  p.speed_continuous.add (topWordEnergy_continuous.comp_continuousOn p.cu)

theorem high_nonneg (t : ℝ) : 0 ≤ p.high t :=
  add_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)

theorem speed_le (t : ℝ) (ht : t ∈ Icc 0 T) (x : Pt n) : ‖p.u t x‖ ≤ p.speed t := by
  have hc : Continuous (p.u t) :=
    p.joint.comp_continuous (f := fun x : Pt n => (t,x))
      (continuous_const.prodMk continuous_id) (fun _ => ⟨ht,mem_univ _⟩)
  exact continuous_class_bound _ hc (p.repU t ht) x

theorem gradient_estimate {H : ℝ} (hH : 0 ≤ H) (hε : 0 ≤ ε)
    (hb : ∀ t ∈ Ioo 0 T, ∀ x, ‖fderiv ℝ (p.u t) x‖ ≤ H * p.high t ∧
      ‖iteratedFDeriv ℝ 2 (p.u t) x‖ ≤ H * p.high t) :
    ∀ t ∈ Icc 0 T, ‖p.g t‖ ≤ ‖p.g 0‖ +
      ∫ s in Icc (0:ℝ) t, gradientRate H (p.U s) (p.r s) (p.g s) := by
  have hA : ContinuousOn (fun s => H * p.high s) (Icc 0 T) :=
    continuousOn_const.mul p.high_continuous
  have hh (s : ℝ) (_ : s ∈ Ioo 0 T) := mul_nonneg hH (p.high_nonneg s)
  apply extend_integral p.cg.norm
    (((continuousOn_const.mul hA).mul p.cg.norm).add ((continuousOn_const.mul hA).mul p.cr.norm))
  intro a b ha hab hbt
  have hi : Icc a b ⊆ Ioo 0 T := fun _ h => ⟨ha.trans_le h.1,h.2.trans_lt hbt⟩
  have hj := hi.trans Ioo_subset_Icc_self
  exact physical_density_W11_hessian_bound p.R p.u p.g p.r
    (fun s => H * p.high s) (fun s => H * p.high s) p.speed
    isOpen_Ioo hi hab hε p.smooth p.space (p.cg.mono hj) (p.cr.mono hj)
    p.repG (fun s hs => p.repR s (Ioo_subset_Icc_self hs)) (hA.mono hj) (hA.mono hj)
    (p.speed_continuous.mono hj) hh hh (fun _ _ => norm_nonneg _)
    (fun s hs x => (hb s hs x).1) (fun s hs x => (hb s hs x).2)
    (fun s hs => p.speed_le s (Ioo_subset_Icc_self hs)) p.density
end Slab

end
end EAS.UniformTime
#print axioms EAS.UniformTime.Slab.speed_continuous
#print axioms EAS.UniformTime.Slab.high_continuous
#print axioms EAS.UniformTime.Slab.high_nonneg
#print axioms EAS.UniformTime.Slab.speed_le
#print axioms EAS.UniformTime.Slab.gradient_estimate
