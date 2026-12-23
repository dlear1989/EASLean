import EASD.DensityRadialSubsolution
import EASD.DensityPhiFieldRegularity
import EASD.DensityPhiTemporalLimit

open MeasureTheory EAS.MixedSobolev PDE
open scoped InnerProductSpace Gradient Topology ENNReal

namespace EAS.HomogeneousEmbedding
noncomputable section
set_option maxHeartbeats 2000000

/-- The integrated W11 gradient estimate for a classical viscous density,
deduced from its SCALAR continuity PDE. The L1 curves represent the actual
density and gradient. A,B,M bound the actual velocity derivatives. No Phi
or gradient evolution inequality, nor any cutoff inequality, is assumed. -/
theorem physical_density_W11_integrated {n : ℕ}
    (R : Point n × ℝ → ℝ) (U : ℝ → Point n → Point n)
    (g : ℝ → Lp (Point n) 1 (volume : Measure (Point n)))
    (r : ℝ → Lp ℝ 1 (volume : Measure (Point n)))
    (A B M : ℝ → ℝ) {I : Set ℝ} {a b ε : ℝ}
    (hI : IsOpen I) (hinterval : Set.Icc a b ⊆ I) (hab : a ≤ b) (hε : 0 ≤ ε)
    (hR : ContDiff ℝ 3 R) (hU : ∀ s ∈ I, ContDiff ℝ 2 (U s))
    (hg : ContinuousOn g (Set.Icc a b)) (hr : ContinuousOn r (Set.Icc a b))
    (hgrep : ∀ s ∈ I, (g s : Point n → Point n) =ᵐ[volume] gradient (fun y => R (y,s)))
    (hrrep : ∀ s ∈ I, (r s : Point n → ℝ) =ᵐ[volume] (fun y => R (y,s)))
    (hA : ContinuousOn A (Set.Icc a b)) (hB : ContinuousOn B (Set.Icc a b))
    (hM : ContinuousOn M (Set.Icc a b))
    (hA0 : ∀ s ∈ I, 0 ≤ A s) (hB0 : ∀ s ∈ I, 0 ≤ B s) (hM0 : ∀ s ∈ I, 0 ≤ M s)
    (hAb : ∀ s ∈ I, ∀ x, 2*‖fderiv ℝ (U s) x‖+|PDE.divergence (U s) x| ≤ A s)
    (hBb : ∀ s ∈ I, ∀ x, ‖gradient (PDE.divergence (U s)) x‖ ≤ B s)
    (hMb : ∀ s ∈ I, ∀ x, ‖U s x‖ ≤ M s)
    (hpde : ∀ s ∈ I, ∀ x, HasDerivAt (fun t => R (x,t))
      (densityScalarEvolution ε (fun y => R (y,s)) (U s) (PDE.divergence (U s)) x) s) :
    ‖g b‖ ≤ ‖g a‖ + ∫ s in Set.Icc a b, A s*‖g s‖+B s*‖r s‖ := by
  apply density_W11_bound_of_phi hg hA hB hr.norm
    (fun s hs => hA0 s (hinterval hs)) (fun s hs => hB0 s (hinterval hs)) (fun _ _ => norm_nonneg _)
  intro δ hδ
  let F := densityGradientPhiField R δ
  let D := densityPhiTimeDerivative R δ
  let H : ℝ → Point n → ℝ := fun s x => B s*|R (x,s)|
  let ρ : ℝ → Point n → ℝ := fun s x => R (x,s)
  have hRe (s : ℝ) (hs : s ∈ I) := density_L1_representative (r s) (ρ s) (hrrep s hs)
  have hFe (s : ℝ) (hs : s ∈ I) := densityPhiField_L1_energy R hδ s (g s) (hgrep s hs)
  have hN : ContinuousOn (fun s => ∫ x, |ρ s x|) (Set.Icc a b) := by
    apply hr.norm.congr
    intro s hs
    exact (hRe s (hinterval hs)).2
  have hX : ContinuousOn (fun s => ∫ x, F s x) (Set.Icc a b) := by
    apply ((densityPhiIntegral_continuous hδ).comp_continuousOn hg).congr
    intro s hs
    exact (hFe s (hinterval hs)).2
  have hRspace (s : ℝ) : ContDiff ℝ 3 (fun x => R (x,s)) := by
    have hs : ContDiff ℝ 3 (fun x : Point n => (x,s)) := contDiff_id.prodMk contDiff_const
    have hh := hR.comp hs
    convert! hh using 1
  have hH (s : ℝ) : Continuous (H s) := by
    exact continuous_const.mul (hRspace s).continuous.abs
  have hpoint (s : ℝ) (hs : s ∈ I) (x : Point n) :
      D s x+(fderiv ℝ (F s) x (U s x)+PDE.divergence (U s) x*F s x)-
      ε*Laplacian.laplacian (F s) x ≤ A s*F s x+H s x := by
    have hh := density_gradient_phi_physical R (U s) x s ε δ hδ hε
      (hR.contDiffAt.of_le (by norm_num)) (hRspace s).contDiffAt (hU s hs).contDiffAt
      (Filter.Eventually.of_forall (hpde s hs))
    rw [(densityPhiField_hasDerivAt hR hδ s x).deriv] at hh
    have hpos : 0 ≤ F s x := densityGradientPhi_nonneg δ _
    have hbnd := add_le_add (mul_le_mul_of_nonneg_right (hAb s hs x) hpos)
      (mul_le_mul_of_nonneg_left (hBb s hs x) (abs_nonneg (R (x,s))))
    change _ ≤ A s*F s x+H s x
    dsimp only [F, D, H] at *
    nlinarith only [hh, hbnd]
  have hwhole := density_subsolution_integrated (f := F) (D := D) (H := H) (r := ρ) (U := U)
    (A := A) (B := B) (M := M) hI hinterval hab hε
    (densityPhiField_joint_contDiff hR hδ).continuous.continuousOn
    (densityPhiTimeDerivative_continuous hR hδ).continuousOn
    (fun s _ x => densityPhiField_hasDerivAt hR hδ s x)
    (fun s _ => densityPhiField_contDiff_space hR hδ s)
    (fun s hs => (hU s hs).of_le (by norm_num)) (fun s _ => hH s)
    (fun s hs => (hFe s hs).1) (fun s hs => (hRe s hs).1)
    (fun s _ x => densityGradientPhi_nonneg δ _) hB0 hA0 hM0
    (fun _ _ _ => le_rfl) hMb hpoint hA hB hM hX hN
  rw [(hFe b (hinterval ⟨hab, le_rfl⟩)).2, (hFe a (hinterval ⟨le_rfl, hab⟩)).2] at hwhole
  have he : (∫ s in Set.Icc a b, A s*(∫ x, F s x)+B s*(∫ x, |ρ s x|)) =
      ∫ s in Set.Icc a b, A s*densityPhiIntegral δ (g s)+B s*‖r s‖ := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [(hFe s (hinterval hs)).2, (hRe s (hinterval hs)).2]
  rw [he] at hwhole
  exact hwhole

end
end EAS.HomogeneousEmbedding

#print axioms EAS.HomogeneousEmbedding.physical_density_W11_integrated
