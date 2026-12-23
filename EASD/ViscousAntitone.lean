import EASD.ViscousMaximum
import EASD.NearRepresentatives
open scoped ENNReal
open MeasureTheory EAS.HomogeneousInterpolation
open Set Metric PDE
open Filter Topology
open scoped Laplacian InnerProductSpace
namespace EAS.Viscous
noncomputable section
variable {n : ℕ} {T : ℝ}

/-- Restart at an arbitrary time and compare the actual essential suprema. -/
theorem velocity_antitone [NeZero n] {σ ε M V N : ℝ} (hs : 0 < σ) (hd : σ < n)
    (hε : 0 ≤ ε)
    {ρ : ℝ → Point n → ℝ} {u : ℝ → Point n → Point n}
    (U : ℝ → Lp (Point n) ∞ (volume : Measure (Point n)))
    (he : ∀ t ∈ Icc 0 T, (U t : Point n → Point n) =ᵐ[volume] u t)
    (hc : ContinuousOn u.uncurry (Icc 0 T ×ˢ univ))
    (hu : ∀ t ∈ Icc 0 T, ∀ x, ‖u t x‖ ≤ V)
    (hr : ∀ t ∈ Ioo 0 T, Integrable (ρ t) ∧ (∀ y, |ρ t y| ≤ M) ∧
      (∀ y, 0 ≤ ρ t y) ∧ (∫ y, |ρ t y|) ≤ N)
    (hp : ∀ t ∈ Ioo 0 T, ∀ x, ContDiffAt ℝ 2 (u t) x ∧
      HasDerivAt (fun s => u s x)
        (ε • Δ (u t) x - fderiv ℝ (u t) x (u t x) + physicalAlignment σ (ρ t) (u t) x) t) :
    AntitoneOn (fun t => ‖U t‖) (Icc 0 T) := by
  intro a ha b hb hab
  have ha0 := ha.1
  have hbT := hb.2
  have h1 (t : ℝ) (ht : t ∈ Icc 0 (b-a)) : t+a ∈ Icc 0 T :=
    ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have h2 (t : ℝ) (ht : t ∈ Ioo 0 (b-a)) : t+a ∈ Ioo 0 T :=
    ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hca : Continuous (u a) := by
    have hh := hc.comp_continuous (f := fun x : Point n => (a,x))
      (continuous_const.prodMk continuous_id) (fun _ => ⟨ha,mem_univ _⟩)
    exact hh
  have hi (x : Point n) : ‖u (0+a) x‖ ≤ ‖U a‖ := by
    rw [zero_add]
    exact continuous_class_bound (U a) hca (he a ha) x
  have hcs : ContinuousOn (fun p : ℝ × Point n => u (p.1+a) p.2)
      (Icc 0 (b-a) ×ˢ univ) :=
    hc.comp (f := fun p : ℝ × Point n => (p.1+a,p.2))
      ((continuous_fst.add continuous_const).prodMk continuous_snd).continuousOn
      (fun p h => ⟨h1 p.1 h.1,mem_univ _⟩)
  have hbound := velocity_maximum (ρ := fun t => ρ (t+a)) (u := fun t => u (t+a))
    (M := M) (N := N) hs hd hε (norm_nonneg (U a)) hcs
    (fun t ht => hu _ (h1 t ht)) hi (fun t ht => hr _ (h2 t ht))
    (fun t ht x => by
      obtain ⟨hx,hdx⟩ := hp _ (h2 t ht) x
      refine ⟨hx,?_⟩
      simpa only [Function.comp_def,smul_eq_mul,one_smul,mul_one] using
        hdx.scomp t ((hasDerivAt_id' t).add_const a))
    (b-a) ⟨sub_nonneg.mpr hab,le_rfl⟩
  rw [sub_add_cancel] at hbound
  have hae : ∀ᵐ x ∂volume, ‖U b x‖ ≤ ‖U a‖ := by
    filter_upwards [he b hb] with x hx
    rw [hx]
    exact hbound x
  change ‖U b‖ ≤ ‖U a‖
  rw [Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable _)]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (eLpNormEssSup_le_of_ae_bound hae)).trans_eq (ENNReal.toReal_ofReal (norm_nonneg _))

end
end EAS.Viscous
#print axioms EAS.Viscous.velocity_antitone
