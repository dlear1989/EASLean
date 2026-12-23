import EASD.HomogeneousGradientOperator

open MeasureTheory SobolevSpace SobolevSpace.Approximation
open scoped ENNReal Topology

namespace EAS.HomogeneousInterpolation
noncomputable section

/-- Canonical L2 transport terms for arbitrary weak homogeneous data, built
from two gradient graphs of reduced order. -/
def weakTransportTermCLM {n k : ℕ} [NeZero n] (hk0 : 0 < k)
    (hk : (n : ℝ) < 2 * k) (i j : Fin n) (β γ : List (Fin n)) :
    EAS.MixedSobolev.VelocitySpace n (k + 1) ℝ →L[ℝ]
      EAS.MixedSobolev.VelocitySpace n (k + 1) ℝ →L[ℝ] Lp ℝ 2 (volume : Measure (Point n)) :=
  (homogeneousLeibnizTermCLM hk0 β γ).bilinearComp
    (homogeneousGradientCLM hk i) (homogeneousGradientCLM hk j)

/-- The actual weak transport terms obey the sharp gradient/top-order bound. -/
theorem weakTransportTermCLM_bound {n k : ℕ} [NeZero n] (hk0 : 0 < k)
    (hk : (n : ℝ) < 2 * k) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ (U V : EAS.MixedSobolev.VelocitySpace n (k + 1) ℝ) (BU BV : ℝ),
      0 ≤ BU → 0 ≤ BV →
      (∀ a : Fin (k + 1) → Fin n, ‖U.val.2 a‖ ≤ BU) →
      (∀ a : Fin (k + 1) → Fin n, ‖V.val.2 a‖ ≤ BV) →
      ∀ (i j : Fin n) (β γ : List (Fin n)), β.length + γ.length = k →
      ‖weakTransportTermCLM hk0 hk i j β γ U V‖ ≤
        C * (‖homogeneousGradientBaseCLM hk i U‖ * BV +
          ‖homogeneousGradientBaseCLM hk j V‖ * BU) := by
  obtain ⟨C, hC, hbound⟩ := homogeneousLeibnizTermCLM_bound (n := n) hk0
  refine ⟨C, hC, fun U V BU BV hBU hBV hU hV i j β γ hs => ?_⟩
  have hS (a : Fin k → Fin n) : ‖(homogeneousGradientCLM hk i U).val.2 a‖ ≤ BU := by
    rw [homogeneousGradientCLM_top]
    exact hU _
  have hT (a : Fin k → Fin n) : ‖(homogeneousGradientCLM hk j V).val.2 a‖ ≤ BV := by
    rw [homogeneousGradientCLM_top]
    exact hV _
  change ‖homogeneousLeibnizTermCLM hk0 β γ (homogeneousGradientCLM hk i U)
    (homogeneousGradientCLM hk j V)‖ ≤ _
  simpa only [homogeneousGradientCLM_base] using
    hbound (homogeneousGradientCLM hk i U) (homogeneousGradientCLM hk j V)
      BU BV hBU hBV hS hT β γ hs

/-- Smooth representatives identify these weak terms with the classical products
of gradient derivatives that occur in the transport expansion. -/
theorem weakTransportTermCLM_smooth_ae {n k : ℕ} [NeZero n] (hk0 : 0 < k)
    (hk : (n : ℝ) < 2 * k) (i j : Fin n) (β γ : List (Fin n))
    (hs : β.length + γ.length = k)
    (U V : EAS.MixedSobolev.VelocitySpace n (k + 1) ℝ) (f g : Point n → ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hU : (U.val.1 : Point n → ℝ) =ᵐ[volume] f) (hV : (V.val.1 : Point n → ℝ) =ᵐ[volume] g) :
    (weakTransportTermCLM hk0 hk i j β γ U V : Point n → ℝ) =ᵐ[volume]
      fun x => PDE.iteratedPartialDeriv β (PDE.partialDeriv i f) x *
        PDE.iteratedPartialDeriv γ (PDE.partialDeriv j g) x := by
  exact homogeneousLeibnizTermCLM_smooth_ae hk0 β γ hs
    (homogeneousGradientCLM hk i U) (homogeneousGradientCLM hk j V)
    (PDE.partialDeriv i f) (PDE.partialDeriv j g)
    (PDE.contDiff_top_iteratedPartialDeriv hf [i])
    (PDE.contDiff_top_iteratedPartialDeriv hg [j])
    (homogeneousGradientCLM_smooth_base_ae hk i U f hf hU)
    (homogeneousGradientCLM_smooth_base_ae hk j V g hg hV)

set_option maxHeartbeats 800000 in
/-- Each weak transport term converges strongly in L2 under common
mollification. Summing and identifying the distributional commutator is still
a separate obligation. -/
theorem weakTransportTermCLM_mollification_tendsto {n k : ℕ} [NeZero n] (hk0 : 0 < k)
    (hk : (n : ℝ) < 2 * k) (i j : Fin n) (β γ : List (Fin n)) (μ : Mollifier n)
    (U V : EAS.MixedSobolev.VelocitySpace n (k + 1) ℝ) :
    Filter.Tendsto (fun ε => weakTransportTermCLM hk0 hk i j β γ
      (EAS.MixedSobolev.mollifyVelocityReal μ ε U) (EAS.MixedSobolev.mollifyVelocityReal μ ε V))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (weakTransportTermCLM hk0 hk i j β γ U V)) := by
  change Filter.Tendsto (fun ε => homogeneousLeibnizTermCLM hk0 β γ
    (homogeneousGradientCLM hk i (EAS.MixedSobolev.mollifyVelocityReal μ ε U))
    (homogeneousGradientCLM hk j (EAS.MixedSobolev.mollifyVelocityReal μ ε V)))
    (nhdsWithin 0 (Set.Ioi 0))
    (𝓝 (homogeneousLeibnizTermCLM hk0 β γ (homogeneousGradientCLM hk i U) (homogeneousGradientCLM hk j V)))
  exact ((homogeneousLeibnizTermCLM_continuous hk0 β γ).tendsto
    (homogeneousGradientCLM hk i U, homogeneousGradientCLM hk j V)).comp
      ((homogeneousGradientCLM_mollification_tendsto hk i μ U).prodMk_nhds
        (homogeneousGradientCLM_mollification_tendsto hk j μ V))

end
end EAS.HomogeneousInterpolation

#print axioms EAS.HomogeneousInterpolation.weakTransportTermCLM
#print axioms EAS.HomogeneousInterpolation.weakTransportTermCLM_bound
#print axioms EAS.HomogeneousInterpolation.weakTransportTermCLM_smooth_ae
#print axioms EAS.HomogeneousInterpolation.weakTransportTermCLM_mollification_tendsto
