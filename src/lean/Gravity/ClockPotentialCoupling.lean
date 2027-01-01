module
public import Gravity.ClockPotentialBalance

/-! Compare actual local readings on nearby scalar jets. No special
coordinates, zero gradient, or conformally flat background are needed. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockRecursion
open ClockKinetic Filter Topology Set MeasureTheory
open scoped ContDiff
open Jet (smooth adjoint partialGrad partialHess evaluate Triple Second)

namespace Potential
open Jet (Spatial firstJet secondJet hessianJet gradientJet)
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
  {π : B →L[ℝ] Site} {C : Coefficients} {H : B → X → ℝ} {q : SectionData B}
variable [FiniteDimensional ℝ B] {Ω : Set B}

namespace chartRange
variable (r : chartRange π C H Ω) (op : IsOpen Ω) {z : B}

include r in
theorem identity (hz : z ∈ Ω) (k : I) : balance C (π z) k := by
  obtain ⟨q,e,_,m,a⟩ := r z hz
  exact e ▸ m.traceBalance q.inside a k

include r op in
theorem coupling (hz : z ∈ Ω) :
    C.e ((π z).1 6) = -2 * deriv C.b ((π z).1 6) := by
  obtain ⟨v,hv⟩ := r.vary hz 0 1
  have t : Tendsto (fun s : ℝ => z + s • v) (𝓝[>] 0) (𝓝 z) := by
    have e : Continuous (fun s : ℝ => z + s • v) := by fun_prop
    simpa using (e.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  obtain ⟨s,y,pos⟩ := ((t.eventually (op.eventually_mem hz)).and
    (eventually_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0))).exists
  have l : 0 < s := pos
  have a : (π (z+s • v)).1 = (π z).1 := by simp [hv]
  have b : (π (z+s • v)).2.1.1 = (π z).2.1.1 := by simp [hv]
  have c : (π (z+s • v)).2.2.1 = (π z).2.2.1 := by simp [hv]
  have e : ∃ k, raisedGrad (π (z+s • v)) k ≠ raisedGrad (π z) k := by
    by_contra! no
    unfold raisedGrad at no
    simp only [a] at no
    have h := raiseInjective (p := π z) (r.positive hz) _ _ no
    have d := congrFun h 0
    simp [hv,l.ne'] at d
  obtain ⟨k,nz⟩ := e
  have d := r.identity y k
  have h := r.identity hz k
  unfold balance at d h
  rw [a,b,c,← h] at d
  have zero := (mul_eq_zero.mp (by rw [mul_sub,d,sub_self] :
    volumeAt (π z).1 * (4*C.e ((π z).1 6) + 8*deriv C.b ((π z).1 6)) *
      (raisedGrad (π (z+s • v)) k - raisedGrad (π z) k) = 0)).resolve_right (sub_ne_zero.mpr nz)
  have hvol : 0 < volumeAt (π z).1 := Real.sqrt_pos.mpr (r.positive hz).det_pos
  linarith [(mul_eq_zero.mp zero).resolve_left hvol.ne']

end chartRange
end Potential
end Gravity.ClockRecursion
