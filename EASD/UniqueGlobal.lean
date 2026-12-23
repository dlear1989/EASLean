import EASD.UniqueShift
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

variable {σ K ε : ℝ} {ρ r : ℝ → Pt n → ℝ} {u v : ℝ → Pt n → Pt n}

theorem short_to_global {P : ℝ → Prop} (C T : ℝ)
    (h : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ T → C*(b-a) ≤ 1/2 → P a → P b)
    (hi : P 0) (t : ℝ) (ht : t ∈ Icc (0:ℝ) T) : P t := by
  obtain ⟨i,hi'⟩ := exists_nat_gt (C*t)
  have he (j : ℕ) (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ T)
      (hs : C*(b-a) ≤ ((j:ℝ)+1)/2) (hp : P a) : P b := by
    induction j generalizing a b with
    | zero => exact h a b ha hab hb (by push_cast at hs; linarith) hp
    | succ j ih =>
      push_cast at hs
      have hj' : 0 ≤ (j:ℝ) := by positivity
      have h1 := ih a ((a+b)/2) ha (by linarith) (by linarith) (by linarith) hp
      exact ih ((a+b)/2) b (by linarith) (by linarith) hb (by linarith) h1
  rcases ht.1.eq_or_lt with h0|h0
  · exact h0 ▸ hi
  exact he (2*i) 0 t le_rfl h0 ht.2 (by push_cast; linarith) hi

theorem euler_unique [NeZero n] (hs : 0 < σ) (hd : σ < n)
    (h : EulerRegular σ T K ρ u) (g : EulerRegular σ T K r v)
    (hi : ρ 0 = r 0) (hj : u 0 = v 0) (t : ℝ) (ht : t ∈ Icc (0:ℝ) T) :
    ρ t = r t ∧ u t = v t := by
  obtain ⟨R,hR,hk⟩ := PDE.Analysis.exists_norm_fderiv_radialCutoff_le n
  refine short_to_global (P:=fun z => ρ z = r z ∧ u z = v z)
    (uniqueConst n σ K R) T ?_ ⟨hi,hj⟩ t ht
  intro a b ha hab hb hc he
  have he' : a+(b-a) ≤ T := by linarith
  have hS := sub_pos.mpr hab
  have hz := unique_short hs hd hS hR hk (h.shift ha he') (g.shift ha he')
    (by simpa using he.1) (by simpa using he.2) hc (b-a) (right_mem_Icc.mpr hS.le)
  simpa using hz

end
end EAS.Mild
#print axioms EAS.Mild.short_to_global
#print axioms EAS.Mild.euler_unique

