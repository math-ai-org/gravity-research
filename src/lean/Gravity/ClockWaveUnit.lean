module
public import Gravity.ClockWaveMotion
public import Gravity.ClockCurvedClosure

/-! Normalize both copies of the smeared Hamiltonian by the speed.
Compute the local bracket at an arbitrary momentum before taking its
configuration reading. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockKinetic.Chart
open Filter Topology Set MeasureTheory
open scoped ContDiff
variable (q : Chart) {A Z b c : ℝ} {Ω : Set X} {f : X → ℝ}
  {N M φ : Patch → ℝ} {g : Metric}

def scaledPair (f : X → ℝ) (b c speed : ℝ) (r : q.Frames)
    (N M : Patch → ℝ) (x : Patch) :=
  q.density x * (q.derivative f b c 0 r N x / speed) * (M x / speed) -
    q.density x * (q.derivative f b c 0 r M x / speed) * (N x / speed)

theorem toRate (f : X → ℝ) (b c : ℝ) (r : q.Frames) (N : Patch → ℝ) (x : Patch) :
    q.density x * q.derivative f b c 0 r N x =
      rate (q.flux f b 0) (q.drift f b c 0)
        (fun y => q.density y * q.fixedPart f b c 0 r y) N x := by
  rw [(q.functionalDerivative f b c 0 r N x).2,contraction,← q.lower]
  simp only [cotangent,responseRate,Jet.variation]
  ring

theorem unitSpeed (op : IsOpen Ω) (balance : b*A = -2*c*Z)
    (law : ∀ z ∈ Ω, f z = f 0 + kinetic A Z z) (pos : 0 < b*A)
    {x : Patch} (hx : q.mom x ∈ Ω) (a : q.geometric g φ x)
    (r : q.Frames) (n : test q.patch N) (m : test q.patch M) :
    q.scaledPair f b c (Real.sqrt (b*A)) r N M x = q.spatial φ (Y N M) x := by
  have e := q.shiftPoint op balance law hx a (Y N M)
  have z := rateFormula (A := q.flux f b 0) (B := q.drift f b c 0)
    (fun y => q.density y * q.fixedPart f b c 0 r y) n m x (q.symFlux f b 0 x)
  rw [e,← toRate,← toRate] at z
  have d : 0 < Real.sqrt (b*A) := Real.sqrt_pos.mpr pos
  unfold scaledPair
  field_simp
  rw [Real.sq_sqrt pos.le]
  linear_combination z

def atMomentum (v : X) : Chart := {q with mom := fun _ => v, diff := differentiableAt_const _}

def vary (r : q.Frames) (v : X) : (q.atMomentum v).Frames :=
  ⟨r.p,r.a,r.grad⟩

theorem coordinates (v : X) (i j : I) :
    (q.atMomentum v).tensor i j q.origin = v (slot i j) := by
  simp [tensor,atMomentum,q.normal,ite_mul]

theorem spatialCenter (φ : Patch → ℝ) (v : X) (W : I → Patch → ℝ) :
    (q.atMomentum v).spatial φ W q.origin =
      2 * (∑ i, ∑ j, v (slot i j) * partialD j (W i) q.origin) +
        v 6 * ∑ i, q.raised φ q.origin i * W i q.origin := by
  simp only [spatial,coordinates]
  simp [atMomentum,q.volume,q.flat,raised,upper]

end Gravity.ClockKinetic.Chart
