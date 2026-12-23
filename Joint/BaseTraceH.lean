/- Adapted from the Open Math OS audit of 5f2c2fe, bridges/BridgeInitialTrace.lean. -/
import BaseLocal
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace EAS.MixedSobolev
open scoped ENNReal Sobolev

namespace EAS.TraceH
noncomputable section
variable {n k : ℕ} {σ T : ℝ} {Z : StateSpace n (k+1)}

/-- The continuous Sobolev curve constructed from an
`InteriorPath` starts at any compatible initial `W^{k+2,2}` element. -/
theorem initial_trace_eq (c : EAS.Mild.InteriorPath σ Z T)
    (Q : C(Icc (0:ℝ) T, Fin n → W^{k+2,2}(ℝ^n)))
    (Q₀ : Fin n → W^{k+2,2}(ℝ^n))
    (hQ : ∀ s i, baseRepresentative (Q s i) =ᵐ[volume] fun x => c.vel s x i)
    (hQ0 : ∀ i, baseRepresentative (Q₀ i) =ᵐ[volume] fun x => Z.2.val.1 x i)
    (i : Fin n) :
    Q ⟨0, left_mem_Icc.mpr c.positive.le⟩ i = Q₀ i := by
  let s0 : Icc (0:ℝ) T := ⟨0, left_mem_Icc.mpr c.positive.le⟩
  have hvel : (fun x => Z.2.val.1 x) =ᵐ[volume] c.vel s0 := by
    have h0 : c.W s0 = Z := c.initial
    simpa only [h0] using c.velocity s0
  have hv_i : (fun x => (Z.2.val.1 x).ofLp i) =ᵐ[volume]
      fun x => (c.vel s0 x).ofLp i := by
    filter_upwards [hvel] with x hx
    exact congrArg (fun v : Point n => v.ofLp i) hx
  have h1 : baseRepresentative (Q s0 i) =ᵐ[volume] baseRepresentative (Q₀ i) :=
    (hQ s0 i).trans (hv_i.symm.trans (hQ0 i).symm)
  exact SobolevSpace.GraphSpace.WkpSpaceOn.ext_of_base_ae isOpen_univ (Q s0 i) (Q₀ i)
    (by simpa only [baseRepresentative, domainMeasure, Measure.restrict_univ] using h1)

end
end EAS.TraceH

#print axioms EAS.TraceH.initial_trace_eq
