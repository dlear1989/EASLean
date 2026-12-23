import EASD.StrongDensityWeak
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
def BoundedLimit.topU (a : Fin (k+2) → Fin n) (t : ℝ) : HeatLp n 2 (Pt n) :=
  (w.state t).2.val.2 a

theorem BoundedLimit.topU_bound (a : Fin (k+2) → Fin n) (t : ℝ) :
    ‖w.topU a t‖ ≤ limitCap Z :=
  (norm_le_pi_norm _ a).trans ((norm_snd_le _).trans ((norm_snd_le (w.state t)).trans (w.bound _)))

theorem BoundedLimit.topU_weak (a : Fin (k+2) → Fin n) :
    Continuous (fun t => toWeakSpace ℝ _ (w.topU a t)) := by
  let L : Fin n → Pt n →L[ℝ] ℝ := fun i => EuclideanSpace.proj i
  let F : Test n × Fin n → HeatLp n 2 (Pt n) →L[ℝ] ℝ :=
    fun r => (L r.2).comp (testPairing 2 r.1)
  have hi : Function.Injective (fun x => fun r => F r x) := by
    intro x y he
    apply test_ext
    intro φ
    exact PiLp.ext fun i => congrFun he (φ,i)
  apply weak_by_tests F hi _ (w.topU_bound a)
  rintro ⟨φ,i⟩
  let ψ := iteratedPartialDerivTest (List.ofFn a) φ
  let c := (-1:ℝ)^(k+2)
  have hc : c ≠ 0 := by unfold c; exact pow_ne_zero _ (by norm_num)
  have he (t : ℝ) : testPairing ∞ ψ (w.state t).2.val.1 =
      c • testPairing 2 φ (w.topU a t) :=
    sub_eq_zero.mp ((mem_graph _).mp (w.state t).2.property a φ)
  have h := ((testPairing ∞ ψ).continuous.comp w.velocity_continuous).const_smul c⁻¹
  change Continuous (fun t => c⁻¹ • testPairing ∞ ψ (w.state t).2.val.1) at h
  simp only [he,inv_smul_smul₀ hc] at h
  exact (L i).continuous.comp h

def vProject (i : Fin n) : HeatLp n 2 (Pt n) →L[ℝ] Row2 n :=
  toDomain.toContinuousLinearMap.comp ((EuclideanSpace.proj i : Pt n →L[ℝ] ℝ).compLpL 2 volume)

def BoundedLimit.uRow (a : Fin (k+2) → Fin n) (i : Fin n) (t : ℝ) :=
  vProject i (w.topU a t)

theorem BoundedLimit.uRow_weak (a : Fin (k+2) → Fin n) (i : Fin n) :
    Continuous (fun t => toWeakSpace ℝ _ (w.uRow a i t)) :=
  (WeakSpace.map (vProject i)).continuous.comp (w.topU_weak a)

local instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩

theorem BoundedLimit.uRow_mem (a : Fin (k+2) → Fin n) (i : Fin n) :
    MemLp (w.uRow a i) 1 (timeMeasure b.T) :=
  mem_time_weak _ (fun t => ((vProject i).le_opNorm (w.topU a t)).trans
    (mul_le_mul_of_nonneg_left (w.topU_bound a t) (norm_nonneg _))) (w.uRow_weak a i) _

end
end EAS.Mild
#print axioms EAS.Mild.BoundedLimit.topU_bound
#print axioms EAS.Mild.BoundedLimit.topU_weak
#print axioms EAS.Mild.BoundedLimit.uRow_weak
#print axioms EAS.Mild.BoundedLimit.uRow_mem

