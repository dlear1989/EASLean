import EASD.ViscousVelocityEquation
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
variable {T ε : ℝ} (hT : 0 ≤ T) 
variable {u : Path (StateSpace n k) T}
variable {Z W : StateSpace n k}

def tested (ζ : Pt n → ℝ) (f : ℝ → Pt n → ℝ) (s : ℝ) := ∫ x, ζ x * f s x

theorem unique_primitive (f D : ℝ → Pt n → ℝ)
    (hf : Continuous f.uncurry) (hD : Continuous D.uncurry)
    (hh : ∀ ζ : Pt n → ℝ, ContDiff ℝ (⊤ : ℕ∞) ζ → HasCompactSupport ζ →
      ∀ s ∈ Ioo (0:ℝ) T, HasDerivAt (tested ζ f) (tested ζ D s) s)
    (ht : t ∈ Ioo (0:ℝ) T) (G : ℝ → Pt n → ℝ)
    (hc : Continuous G.uncurry) (hd : ∀ s y, HasDerivAt (fun a => G a y) (D s y) s)
    (hgt : G t = f t) (s : ℝ) (hs : s ∈ Ioo (0:ℝ) T) : f s = G s := by
    have ha : Continuous (f s) := hf.comp (continuous_const.prodMk continuous_id)
    have hb : Continuous (G s) := hc.comp (show Continuous (fun x : Pt n => (s,x)) from continuous_const.prodMk continuous_id)
    refine Measure.eq_of_ae_eq (μ:=volume) ?_ ha hb
    apply ae_eq_of_integral_contDiff_smul_eq ha.locallyIntegrable hb.locallyIntegrable
    intro ζ hζ hz
    have hzero (a) (h : a ∈ Ioo (0:ℝ) T) :
        HasDerivAt (tested ζ f - tested ζ G) 0 a := by
      have hg : HasDerivAt (tested ζ G) (tested ζ D a) a :=
        density_cutoff_hasDerivAt_integral (f:=G) (D:=D) isOpen_Ioo hζ.continuous hz
          hc.continuousOn hD.continuousOn (fun r _ => hd r) h
      simpa only [sub_self] using (hh ζ hζ hz a h).sub hg
    have hle := (convex_Ioo (0:ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun a h => (hzero a h).hasDerivWithinAt) (fun _ _ => le_rfl) ht hs
    simp only [norm_zero,zero_mul,Pi.sub_apply] at hle
    have ht' : tested ζ G t = tested ζ f t := by unfold tested; rw [hgt]
    rw [ht',sub_self,sub_zero] at hle
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hle (norm_nonneg _)))

theorem primitive_test (f D : ℝ → Pt n → ℝ)
    (hf : Continuous f.uncurry) (hD : Continuous D.uncurry)
    (hh : ∀ ζ : Pt n → ℝ, ContDiff ℝ (⊤ : ℕ∞) ζ → HasCompactSupport ζ →
      ∀ s ∈ Ioo (0:ℝ) T, HasDerivAt (tested ζ f) (tested ζ D s) s)
    (ht : t ∈ Ioo (0:ℝ) T) (x : Pt n) : HasDerivAt (fun s => f s x) (D t x) t := by
  let G := fun s y => (∫ r in t..s, D r y) + f t y
  have hc : Continuous G.uncurry := by
    have hu : Continuous (Function.uncurry (fun z : ℝ × Pt n => fun r => D r z.2)) :=
      hD.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst))
    exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (μ := volume) (a₀ := t) hu continuous_fst).add
      (hf.comp (continuous_const.prodMk continuous_snd))
  have hd (s : ℝ) (y : Pt n) : HasDerivAt (fun a => G a y) (D s y) s := by
    have hu : Continuous (fun r => D r y) := hD.comp (continuous_id.prodMk continuous_const)
    exact (intervalIntegral.integral_hasDerivAt_right (hu.intervalIntegrable t s)
      (hu.stronglyMeasurableAtFilter _ _) hu.continuousAt).add_const _
  have hgt : G t = f t := by funext y; simp [G]
  have he := unique_primitive f D hf hD hh ht G hc hd hgt
  apply (hd t x).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
  exact congrFun (he s hs) x

end
end EAS.Mild
#print axioms EAS.Mild.unique_primitive
#print axioms EAS.Mild.primitive_test

