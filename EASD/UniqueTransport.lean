import EASD.UniqueRhoMass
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
set_option maxHeartbeats 350000
variable {n k m : ℕ} {t : ℝ}
open scoped Convolution

open scoped NNReal
variable {T : ℝ}

variable {σ K ε : ℝ} {ρ r : ℝ → Pt n → ℝ} {u v : ℝ → Pt n → Pt n}

def pin (hT : 0 ≤ T) (t : ℝ) : ℝ := projIcc 0 T hT t

theorem pin_eq (hT : 0 ≤ T) (ht : t ∈ Icc (0:ℝ) T) : pin hT t = t := by
  unfold pin
  rw [projIcc_of_mem hT ht]

theorem pin_sub_cont {a b : ℝ → Pt n → ℝ} (hT : 0 ≤ T)
    (ha : Continuous a.uncurry) (hb : Continuous b.uncurry) :
    Continuous ((a-b) ∘ pin hT).uncurry := by
  have hc : Continuous (pin hT) := continuous_subtype_val.comp continuous_projIcc
  have hj : Continuous (fun p : ℝ × Pt n => (pin hT p.1,p.2)) :=
    (hc.comp continuous_fst).prodMk continuous_snd
  exact (ha.comp hj).sub (hb.comp hj)

theorem density_transport (hT : 0 ≤ T)
    (h : EulerRegular σ T K ρ u) (g : EulerRegular σ T K r v)
    (d : ∀ t ∈ Icc (0:ℝ) T, PairControl ε (ρ t-r t) (u t-v t)) :
    TransportOne T ((ρ-r) ∘ pin hT) ((rhoRate ρ u - rhoRate r v) ∘ pin hT)
      (u ∘ pin hT) K ε ((n:ℝ)*K) ((1+(n:ℝ))*K*ε) := by
  have hj (s) : pin hT s ∈ Icc (0:ℝ) T := (projIcc 0 T hT s).property
  constructor
  · exact pin_sub_cont hT h.rc g.rc
  · exact pin_sub_cont hT h.rate g.rate
  · intro s
    exact (h.cr _ (hj s)).sub (g.cr _ (hj s))
  · exact fun s => h.cu _ (hj s)
  · intro s j x
    simp only [Function.comp_apply,pin_eq hT (Ioo_subset_Icc_self j)]
    apply ((h.toEulerControl.rho_dt j x).sub (g.toEulerControl.rho_dt j x)).congr_of_eventuallyEq
    filter_upwards [Icc_mem_nhds j.1 j.2] with z hz
    rw [pin_eq hT hz]
    rfl
  · exact fun s => (h.pair _ (hj s)).vel
  · exact fun s => (h.pair _ (hj s)).div (h.ud _ (hj s))
  · intro s
    refine ⟨(d _ (hj s)).int,?_⟩
    simp only [Real.norm_eq_abs]
    exact (d _ (hj s)).mass
  · exact fun s => density_source_mass h.toEulerControl g.toEulerControl d (hj s)

end
end EAS.Mild
#print axioms EAS.Mild.pin_sub_cont
#print axioms EAS.Mild.pin_eq
#print axioms EAS.Mild.density_transport

