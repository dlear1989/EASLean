import EASD.ViscousMass
import EASD.ViscousMaximum
import EASD.ViscousPositivity
import EASD.DensityPhiFieldRegularity
open EAS.HomogeneousInterpolation (physicalAlignment)
open SobolevSpace.Approximation
open MeasureTheory EAS.HomogeneousEmbedding
open Set Metric PDE
open Filter Topology
open scoped Laplacian InnerProductSpace
namespace EAS.Viscous
noncomputable section
variable {n : ℕ} {T : ℝ}

/-- Mass and maximum lemma on a compact slab for the classical physical
system. The size of the preliminary bounds does not enter the conclusion. -/
theorem mass_maximum [NeZero n] {σ ε M V K B : ℝ} (hs : 0 < σ) (hd : σ < n)
    (hε : 0 ≤ ε) (hK : 0 ≤ K) (hV : 0 ≤ V) (hB : 0 ≤ B)
    {ρ : ℝ → Point n → ℝ} {u : ℝ → Point n → Point n}
    (r : ℝ → Lp ℝ 1 (volume : Measure (Point n)))
    (hr : ContinuousOn r (Icc 0 T))
    (hrep : ∀ t ∈ Icc 0 T, (r t : Point n → ℝ) =ᵐ[volume] ρ t)
    (hc : ContinuousOn ρ.uncurry (Icc 0 T ×ˢ univ))
    (hcu : ContinuousOn u.uncurry (Icc 0 T ×ˢ univ))
    (hD : ContinuousOn (fun p : ℝ × Point n =>
      densityScalarEvolution ε (ρ p.1) (u p.1) (PDE.divergence (u p.1)) p.2)
      (Ioo 0 T ×ˢ univ))
    (hm : ∀ t ∈ Icc 0 T, ∀ x, |ρ t x| ≤ M)
    (hv : ∀ t ∈ Icc 0 T, ∀ x, ‖u t x‖ ≤ V)
    (hq : ∀ t ∈ Ioo 0 T, ∀ x, -K ≤ PDE.divergence (u t) x)
    (hi : ∀ x, 0 ≤ ρ 0 x) (hb : ∀ x, ‖u 0 x‖ ≤ B)
    (hf : ∀ t ∈ Ioo 0 T, ContDiff ℝ 2 (ρ t))
    (hu : ∀ t ∈ Ioo 0 T, ContDiff ℝ 2 (u t))
    (htime : ∀ t ∈ Ioo 0 T, ∀ x, HasDerivAt (fun s => ρ s x)
      (densityScalarEvolution ε (ρ t) (u t) (PDE.divergence (u t)) x) t)
    (hvel : ∀ t ∈ Ioo 0 T, ∀ x, HasDerivAt (fun s => u s x)
      (ε • Δ (u t) x - fderiv ℝ (u t) x (u t x) + physicalAlignment σ (ρ t) (u t) x) t) :
    ∀ a ∈ Icc 0 T, (∀ x, 0 ≤ ρ a x) ∧ ‖r a‖ = ‖r 0‖ ∧ (∀ x, ‖u a x‖ ≤ B) := by
  intro a ha
  have hz : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl,ha.1.trans ha.2⟩
  have hv' (t : ℝ) (ht : t ∈ Ioo 0 T) := hv t (Ioo_subset_Icc_self ht)
  have hp := density_nonnegative hε hK (ρ := ρ) (u := u) hc hm hi hv' hq
    (fun t ht x => ⟨(hf t ht).contDiffAt,htime t ht x⟩)
  have he (t : ℝ) (ht : t ∈ Icc 0 T) := density_L1_representative (r t) (ρ t) (hrep t ht)
  have hnorm (t : ℝ) (ht : t ∈ Icc 0 T) : (∫ x, ρ t x) = ‖r t‖ := by
    rw [← (he t ht).2]
    exact integral_congr_ae (Eventually.of_forall (fun x => (abs_of_nonneg (hp t ht x)).symm))
  obtain ⟨s,_,hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0,hz⟩ hr.norm
  have hmass := mass_conserved (N := ‖r s‖) hε hV hc hD (fun t ht => (he t ht).1)
    (fun t ht => (hnorm t (Ioo_subset_Icc_self ht)).trans_le (@hmax t (Ioo_subset_Icc_self ht)))
    (fun t ht => hp t (Ioo_subset_Icc_self ht)) hv' hf
    (fun t ht => (hu t ht).of_le (by norm_num)) htime
  have hconst (t : ℝ) (ht : t ∈ Icc 0 T) :=
    (hnorm t ht).symm.trans ((hmass t ht).trans (hnorm 0 hz))
  refine ⟨hp a ha, hconst a ha, velocity_maximum (N := ‖r 0‖) (ρ := ρ) (u := u)
    (M := M) hs hd hε hB hcu hv hb ?_ (fun t ht x =>
      ⟨(hu t ht).contDiffAt,hvel t ht x⟩) a ha⟩
  intro t ht
  have htt := Ioo_subset_Icc_self ht
  exact ⟨(he t htt).1,hm t htt,hp t htt,((he t htt).2.trans (hconst t htt)).le⟩

end
end EAS.Viscous
#print axioms EAS.Viscous.mass_maximum
