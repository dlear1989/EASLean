/- Adapted from the Open Math OS audit of 5f2c2fe, bridges/ReviewerBridges.lean. -/
import BaseLocal
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace EAS.MixedSobolev EAS.UniformTime
open scoped ENNReal Sobolev
local notation "Pt" => EAS.MixedSobolev.Point
namespace EAS.Mild
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096

variable {n k : ℕ} [NeZero n] {σ T : ℝ} {Z : StateSpace n (k+1)}

omit [NeZero n] in
/-- Injectivity of the graph-space representation on the whole space. -/
theorem wkp_ext_univ {r : ℕ} {p : ℝ≥0∞} (U V : WkpSpace n r p)
    (h : baseRepresentative U =ᵐ[volume] baseRepresentative V) : U = V := by
  apply WkpSpaceOn.ext_of_base_ae isOpen_univ
  simpa only [baseRepresentative, domainMeasure, Measure.restrict_univ] using h

/-- The continuous `H^{k+2}` representative of `InteriorPath.velocity_H` has the
prescribed initial trace whenever its initial base matches `Q₀`. -/
theorem exists_velocity_H_initial_trace
    (hk : (n : ℝ) < 2 * k) (hs : 0 < σ) (hd : σ < n) (ht : (n:ℝ) < 2*σ)
    (c : InteriorPath σ Z T)
    {Q₀ : Fin n → W^{k+2,2}(ℝ^n)}
    (hQ₀ : ∀ i, baseRepresentative (Q₀ i) =ᵐ[volume] fun x => Z.2.val.1 x i) :
    ∃ Q : C(Icc (0:ℝ) T, Fin n → W^{k+2,2}(ℝ^n)),
      (∀ s i, baseRepresentative (Q s i) =ᵐ[volume] fun x => c.vel s x i) ∧
      Q ⟨0, left_mem_Icc.mpr c.positive.le⟩ = Q₀ := by
  have hi : MemLp (Z.2.val.1 : Pt n → Pt n) 2 volume := by
    apply memLp_piLp_iff.mpr
    intro i
    exact (Lp.memLp (wholeSpaceL2Equiv ((Q₀ i).val (baseIndex n (k+2))))).ae_eq
      ((wholeSpaceL2Equiv_ae _).trans (hQ₀ i))
  obtain ⟨Q,hQ⟩ := c.velocity_H hk hs hd ht hi
  refine ⟨Q,hQ,?_⟩
  funext i
  apply wkp_ext_univ
  have hv0 : ∀ i : Fin n, (fun x => (c.vel 0 x).ofLp i) =ᵐ[volume] (fun x => (Z.2.val.1 x).ofLp i) := by
    intro i
    have e := c.velocity ⟨0, left_mem_Icc.mpr c.positive.le⟩
    rw [c.initial] at e
    filter_upwards [e.symm] with x hx
    exact congrArg (fun y : Pt n => y.ofLp i) hx
  have hbase : baseRepresentative (Q ⟨0, left_mem_Icc.mpr c.positive.le⟩ i) =ᵐ[volume]
      baseRepresentative (Q₀ i) := by
    filter_upwards [hQ ⟨0, left_mem_Icc.mpr c.positive.le⟩ i, hv0 i, (hQ₀ i).symm] with x h1 h2 h3
    exact h1.trans (h2.trans h3)
  exact hbase

omit [NeZero n] in
/-- Any two continuous `H^{k+2}` representatives of the same `InteriorPath`
velocity are equal. -/
theorem velocity_H_representative_unique
    {Q Q' : C(Icc (0:ℝ) T, Fin n → W^{k+2,2}(ℝ^n))}
    (c : InteriorPath σ Z T)
    (hQ : ∀ s i, baseRepresentative (Q s i) =ᵐ[volume] fun x => c.vel s x i)
    (hQ' : ∀ s i, baseRepresentative (Q' s i) =ᵐ[volume] fun x => c.vel s x i) :
    Q = Q' := by
  apply ContinuousMap.ext
  intro s
  funext i
  apply wkp_ext_univ
  filter_upwards [hQ s i, (hQ' s i).symm] with x h1 h2
  exact h1.trans h2

/-- The inhomogeneous local existence theorem, strengthened with the explicit
initial trace `Q(0)=Q₀` and uniqueness of the `H^{k+2}` representative `Q`. -/
theorem inhomogeneous_local_trace
    (hk : (n : ℝ) < 2 * k) (hs : 0 < σ) (hd : σ < n) (ht : (n:ℝ) < 2*σ) :
    ∃ B : ℝ, 0 < B ∧ ∀ Z : StateSpace n (k+1), NonnegativeData Z →
      ∀ Q₀ : Fin n → W^{k+2,2}(ℝ^n),
      (∀ i, baseRepresentative (Q₀ i) =ᵐ[volume] fun x => Z.2.val.1 x i) →
      let S := 1/(2*B*initialSize Z)
      ∃ c : InteriorPath σ Z S, ∃ Q : C(Icc (0:ℝ) S,Fin n → W^{k+2,2}(ℝ^n)),
        (∀ s i, baseRepresentative (Q s i) =ᵐ[volume] fun x => c.vel s x i) ∧
        Q ⟨0, left_mem_Icc.mpr c.positive.le⟩ = Q₀ ∧
        (∀ Q' : C(Icc (0:ℝ) S,Fin n → W^{k+2,2}(ℝ^n)),
          (∀ s i, baseRepresentative (Q' s i) =ᵐ[volume] fun x => c.vel s x i) → Q' = Q) := by
  obtain ⟨B,hB,h⟩ := interior_local_to_maximal hk hs hd
  refine ⟨B,hB,fun Z hp Q₀ hQ₀ => ?_⟩
  obtain ⟨c⟩ := (h Z hp).1
  obtain ⟨Q,hQ,h0⟩ := exists_velocity_H_initial_trace (n:=n) (k:=k) (σ:=σ)
    hk hs hd ht c hQ₀
  exact ⟨c,Q,hQ,h0,fun Q' hQ' => velocity_H_representative_unique c hQ' hQ⟩

omit [NeZero n] in
/-- The finite dichotomy of `interior_local_to_maximal` determines the maximal
lifespan as the supremum of the classical lifetimes without stating `IsLUB`. -/
theorem isLUB_lifetimes_of_live_eq_Ico
    {L : ℝ} (hL : 0 < L)
    (hlive : live σ Z = Ico 0 L) :
    IsLUB (lifetimes σ Z) L := by
  constructor
  · intro U hU
    obtain ⟨c⟩ := hU
    have hmem : U ∈ live σ Z := ⟨U, ⟨c⟩, ⟨c.positive.le, le_rfl⟩⟩
    rw [hlive] at hmem
    exact le_of_lt hmem.2
  · intro b hb
    by_contra hle
    have hlt : b < L := not_le.mp hle
    let t := (max b 0 + L) / 2
    have hmaxlt : max b 0 < L := max_lt hlt hL
    have hbmax : b ≤ max b 0 := le_max_left b 0
    have h0max : 0 ≤ max b 0 := le_max_right b 0
    have ht_b : b < t := by dsimp [t]; linarith
    have htL : t < L := by dsimp [t]; linarith
    have ht0 : 0 ≤ t := by dsimp [t]; linarith
    have htmem : t ∈ live σ Z := by rw [hlive]; exact ⟨ht0, htL⟩
    obtain ⟨U, hU, htU⟩ := htmem
    obtain ⟨c⟩ := hU
    have hub : U ≤ b := hb ⟨c⟩
    have htUle : t ≤ U := htU.2
    linarith

/-- Encoding of paper-style density and velocity data into the Lean `StateSpace`,
together with the initial `H^{k+2}` element `Q₀`.
The density is supplied by its compatible `H^{k+1}` and `W^{1,1}` packages; the
velocity by its `L∞` representative, its `L²` membership, and its order-`k+2`
weak derivatives. -/
theorem raw_state_encoding {n k : ℕ} [NeZero n]
    (ρH : SobolevSpace.GlobalSobolevSpace n (k+1) 2)
    (ρW : SobolevSpace.GlobalSobolevSpace n 1 1)
    (heq : ρW.toFun = ρH.toFun) (hpos : ∀ᵐ x ∂volume, 0 ≤ ρH.toFun x)
    (u : Pt n → Pt n) (hu : MemLp u ⊤ volume) (hu2 : MemLp u 2 volume)
    (g : (Fin (k+2) → Fin n) → Pt n → Pt n)
    (hg : ∀ a, MemLp (g a) 2 volume)
    (hw : ∀ a, SobolevSpace.VectorValued.HasWeakDerivativeOn ⊤ (List.ofFn a) u (g a)) :
    ∃ Z : StateSpace n (k+1), NonnegativeData Z ∧
      (⇑(massClass Z.1) =ᵐ[volume] ρH.toFun) ∧
      ((Z.2.val.1 : Pt n → Pt n) =ᵐ[volume] u) ∧
      ∃ Q₀ : Fin n → W^{k+2,2}(ℝ^n),
        ∀ i, baseRepresentative (Q₀ i) =ᵐ[volume] fun x => (u x).ofLp i := by
  obtain ⟨Z, hH, hV, hG⟩ := EAS.MixedSobolev.exists_state
    (n := n) (m := k+1) ρH ρW heq u hu g hg hw
  have hnonneg : NonnegativeData Z := by
    unfold NonnegativeData
    filter_upwards [mass_base Z.1, hH, hpos] with x hm hh hx
    rw [hm, densityHGraph_base, hh]
    exact hx
  have hi : MemLp (Z.2.val.1 : Pt n → Pt n) 2 volume := hu2.ae_eq hV.symm
  have hmem_proj (i : Fin n) : MemLp
      ((mapHomogeneous (EuclideanSpace.proj i : Pt n →L[ℝ] ℝ) Z.2).val.1 : Pt n → ℝ) 2 volume := by
    let L : Pt n →L[ℝ] ℝ := EuclideanSpace.proj i
    have hnorm : MemLp (fun x => ‖L‖ * ‖(Z.2.val.1) x‖) 2 volume :=
      hi.norm.const_mul ‖L‖
    have hL : MemLp (fun x => L ((Z.2.val.1) x)) 2 volume := by
      refine MemLp.mono hnorm (L.continuous.comp_aestronglyMeasurable hi.aestronglyMeasurable) ?_
      filter_upwards with x
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg L) (norm_nonneg _))]
      exact L.le_opNorm _
    have hcomp := L.coeFn_compLp' (Z.2.val.1)
    exact MemLp.ae_eq hcomp.symm hL
  choose Q₀ hQ₀ using fun i : Fin n =>
    EAS.HomogeneousEmbedding.integer_graph_of_base (k := k+2)
      (mapHomogeneous (EuclideanSpace.proj i : Pt n →L[ℝ] ℝ) Z.2)
      (hmem_proj i)
  refine ⟨Z, hnonneg, ?_, hV, Q₀, ?_⟩
  · exact (mass_base Z.1).trans (by rw [densityHGraph_base]; exact hH)
  · intro i
    have heq_proj : (fun x => (mapHomogeneous
          (EuclideanSpace.proj i : Pt n →L[ℝ] ℝ) Z.2).val.1 x)
        =ᵐ[volume] fun x => (Z.2.val.1 x).ofLp i := by
      have h := (EuclideanSpace.proj i : Pt n →L[ℝ] ℝ).coeFn_compLp' (Z.2.val.1)
      simpa only [mapHomogeneous, PiLp.proj_apply] using h
    have hVproj : (fun x => (Z.2.val.1 x).ofLp i) =ᵐ[volume] fun x => (u x).ofLp i := by
      filter_upwards [hV] with x hx
      exact congrArg (fun y : Pt n => y.ofLp i) hx
    exact (hQ₀ i).trans (heq_proj.trans hVproj)

/-- End-to-end raw-data existence statement: encoded paper data plus `u ∈ L²`
give an `InteriorPath` on the uniform time scale with a continuous `H^{k+2}`
representative having the prescribed initial trace. -/
theorem raw_inhomogeneous_local {n k : ℕ} [NeZero n] {σ : ℝ}
    (hk : (n : ℝ) < 2 * k) (hs : 0 < σ) (hd : σ < n) (ht : (n:ℝ) < 2*σ)
    : ∃ B : ℝ, 0 < B ∧ ∀
    (ρH : SobolevSpace.GlobalSobolevSpace n (k+1) 2)
    (ρW : SobolevSpace.GlobalSobolevSpace n 1 1)
    (_heq : ρW.toFun = ρH.toFun) (_hpos : ∀ᵐ x ∂volume, 0 ≤ ρH.toFun x)
    (u : Pt n → Pt n) (_hu : MemLp u ⊤ volume) (_hu2 : MemLp u 2 volume)
    (g : (Fin (k+2) → Fin n) → Pt n → Pt n)
    (_hg : ∀ a, MemLp (g a) 2 volume)
    (_hw : ∀ a, SobolevSpace.VectorValued.HasWeakDerivativeOn ⊤ (List.ofFn a) u (g a)),
    ∃ Z : StateSpace n (k+1), NonnegativeData Z ∧
      (⇑(massClass Z.1) =ᵐ[volume] ρH.toFun) ∧
      ((Z.2.val.1 : Pt n → Pt n) =ᵐ[volume] u) ∧
      let S := 1/(2*B*initialSize Z)
      ∃ Q₀ : Fin n → W^{k+2,2}(ℝ^n),
        (∀ i, baseRepresentative (Q₀ i) =ᵐ[volume] fun x => (u x).ofLp i) ∧
        ∃ c : InteriorPath σ Z S, ∃ Q : C(Icc (0:ℝ) S,Fin n → W^{k+2,2}(ℝ^n)),
          (∀ s i, baseRepresentative (Q s i) =ᵐ[volume] fun x => c.vel s x i) ∧
          Q ⟨0, left_mem_Icc.mpr c.positive.le⟩ = Q₀ := by
  obtain ⟨B, hB, hloc⟩ := inhomogeneous_local_trace (n:=n) (k:=k) (σ:=σ) hk hs hd ht
  refine ⟨B,hB,?_⟩
  intro ρH ρW heq hpos u hu hu2 g hg hw
  obtain ⟨Z, hnonneg, hmass, hvel, Q₀, hQ₀⟩ :=
    raw_state_encoding (n:=n) (k:=k) ρH ρW heq hpos u hu hu2 g hg hw
  have hQ₀Z : ∀ i, baseRepresentative (Q₀ i) =ᵐ[volume] fun x => (Z.2.val.1 x).ofLp i := by
    intro i
    filter_upwards [hQ₀ i, hvel.symm] with x h1 h2
    rw [h1]
    exact congrArg (fun y : Pt n => y.ofLp i) h2
  have h := hloc Z hnonneg Q₀ hQ₀Z
  dsimp only at h
  obtain ⟨c, Q, hQ, h0, _⟩ := h
  exact ⟨Z, hnonneg, hmass, hvel, Q₀, hQ₀, c, Q, hQ, h0⟩

/-- Every `InteriorPath` with nonnegative encoded initial density extends to the
classical `EulerPath` class, with pointwise nonnegative density, conserved mass,
and the initial `L∞` velocity bound. This recovers the paper's classical-solution
properties from the weak `InteriorPath` output of `interior_local_to_maximal`. -/
theorem interior_path_classical_bounds
    {n k : ℕ} [NeZero n] {σ T : ℝ} {Z : StateSpace n (k+1)}
    (hk : (n : ℝ) < 2 * k) (hs : 0 < σ) (hd : σ < n)
    (c : InteriorPath σ Z T) (hp : NonnegativeData Z) :
    ∃ b : EulerPath σ Z T, b.W = c.W ∧
      (∀ s ∈ Icc (0:ℝ) T, b.rho s = c.rho s ∧ b.vel s = c.vel s) ∧
      b.Nonnegative ∧
      (∀ t ∈ Icc (0:ℝ) T,
        (∫ x, b.rho t x) = ‖massClass Z.1‖ ∧
        ∀ x, ‖b.vel t x‖ ≤ ‖Z.2.val.1‖) := by
  obtain ⟨b, hb, h⟩ := c.extend hk hs hd
  refine ⟨b, hb, h, ?_, ?_⟩
  · exact b.positive_data hk hs hd hp
  · intro t j
    exact b.basic_bounds hk hs hd hp t j

/-- The same conclusion for the inhomogeneous-time `InteriorPath` combined with
the prescribed `H^{k+2}` initial trace. -/
theorem inhomogeneous_local_classical
    {n k : ℕ} [NeZero n] {σ : ℝ}
    (hk : (n : ℝ) < 2 * k) (hs : 0 < σ) (hd : σ < n) (ht : (n:ℝ) < 2*σ) :
    ∃ B : ℝ, 0 < B ∧ ∀ Z : StateSpace n (k+1), NonnegativeData Z →
      ∀ Q₀ : Fin n → W^{k+2,2}(ℝ^n),
      (∀ i, baseRepresentative (Q₀ i) =ᵐ[volume] fun x => Z.2.val.1 x i) →
      let S := 1/(2*B*initialSize Z)
      ∃ c : InteriorPath σ Z S, ∃ b : EulerPath σ Z S,
        ∃ Q : C(Icc (0:ℝ) S,Fin n → W^{k+2,2}(ℝ^n)),
        (∀ s i, baseRepresentative (Q s i) =ᵐ[volume] fun x => c.vel s x i) ∧
        Q ⟨0,left_mem_Icc.mpr c.positive.le⟩ = Q₀ ∧
        b.W = c.W ∧
        (∀ s ∈ Icc (0:ℝ) S, b.rho s = c.rho s ∧ b.vel s = c.vel s) ∧
        b.Nonnegative ∧
        (∀ t ∈ Icc (0:ℝ) S,
          (∫ x, b.rho t x) = ‖massClass Z.1‖ ∧
          ∀ x, ‖b.vel t x‖ ≤ ‖Z.2.val.1‖) := by
  obtain ⟨B, hB, hloc⟩ := inhomogeneous_local_trace hk hs hd ht
  refine ⟨B, hB, fun Z hp Q₀ hQ₀ => ?_⟩
  obtain ⟨c,Q,hQ,h0,_⟩ := hloc Z hp Q₀ hQ₀
  obtain ⟨b, hb, hb_eq, hpos, hbounds⟩ :=
    interior_path_classical_bounds hk hs hd c hp
  exact ⟨c, b, Q, hQ, h0, hb, hb_eq, hpos, hbounds⟩

/-- For an already encoded state `Z`, the existence of the inhomogeneous `H^{k+2}`
initial element `Q₀` matching `Z.2.val.1` is equivalent to the initial velocity
base being in `L²` (the order-`k+2` weak derivatives are already in `VelocitySpace`). -/
theorem exists_Q0_of_memLp {n k : ℕ} [NeZero n] (Z : StateSpace n (k+1))
    (hi : MemLp (Z.2.val.1 : Pt n → Pt n) 2 volume) :
    ∃ Q₀ : Fin n → W^{k+2,2}(ℝ^n),
      ∀ i, baseRepresentative (Q₀ i) =ᵐ[volume] fun x => (Z.2.val.1 x).ofLp i := by
  have hmem_proj (i : Fin n) : MemLp
      ((mapHomogeneous (EuclideanSpace.proj i : Pt n →L[ℝ] ℝ) Z.2).val.1 : Pt n → ℝ) 2 volume := by
    let L : Pt n →L[ℝ] ℝ := EuclideanSpace.proj i
    have hnorm : MemLp (fun x => ‖L‖ * ‖(Z.2.val.1) x‖) 2 volume := hi.norm.const_mul ‖L‖
    have hL : MemLp (fun x => L ((Z.2.val.1) x)) 2 volume := by
      refine MemLp.mono hnorm (L.continuous.comp_aestronglyMeasurable hi.aestronglyMeasurable) ?_
      filter_upwards with x
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg L) (norm_nonneg _))]
      exact L.le_opNorm _
    exact MemLp.ae_eq (L.coeFn_compLp' (Z.2.val.1)).symm hL
  choose Q₀ hQ₀ using fun i : Fin n =>
    EAS.HomogeneousEmbedding.integer_graph_of_base (k := k+2)
      (mapHomogeneous (EuclideanSpace.proj i : Pt n →L[ℝ] ℝ) Z.2) (hmem_proj i)
  refine ⟨Q₀, fun i => ?_⟩
  have heq_proj : (fun x => (mapHomogeneous
        (EuclideanSpace.proj i : Pt n →L[ℝ] ℝ) Z.2).val.1 x)
      =ᵐ[volume] fun x => (Z.2.val.1 x).ofLp i := by
    have h := (EuclideanSpace.proj i : Pt n →L[ℝ] ℝ).coeFn_compLp' (Z.2.val.1)
    simpa only [mapHomogeneous, PiLp.proj_apply] using h
  exact (hQ₀ i).trans heq_proj

theorem exists_Q0_iff_memLp {n k : ℕ} [NeZero n] (Z : StateSpace n (k+1)) :
    (∃ Q₀ : Fin n → W^{k+2,2}(ℝ^n),
      ∀ i, baseRepresentative (Q₀ i) =ᵐ[volume] fun x => (Z.2.val.1 x).ofLp i) ↔
      MemLp (Z.2.val.1 : Pt n → Pt n) 2 volume := by
  constructor
  · rintro ⟨Q₀, hQ₀⟩
    apply memLp_piLp_iff.mpr
    intro i
    exact (Lp.memLp (wholeSpaceL2Equiv ((Q₀ i).val (baseIndex n (k+2))))).ae_eq
      ((wholeSpaceL2Equiv_ae _).trans (hQ₀ i))
  · exact exists_Q0_of_memLp Z
end
end EAS.Mild

#print axioms EAS.Mild.wkp_ext_univ
#print axioms EAS.Mild.exists_velocity_H_initial_trace
#print axioms EAS.Mild.velocity_H_representative_unique
#print axioms EAS.Mild.inhomogeneous_local_trace
#print axioms EAS.Mild.isLUB_lifetimes_of_live_eq_Ico
#print axioms EAS.Mild.raw_state_encoding
#print axioms EAS.Mild.raw_inhomogeneous_local
#print axioms EAS.Mild.interior_path_classical_bounds
#print axioms EAS.Mild.inhomogeneous_local_classical
#print axioms EAS.Mild.exists_Q0_of_memLp
#print axioms EAS.Mild.exists_Q0_iff_memLp
