module
public import Gravity.ClockReadingFixed

/-! The displacement and momentum readings concern the same density H
on the same state. Coefficients measured at one reference point give
a single coupling throughout the field range. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockRecursion
open ClockKinetic Filter Topology Set MeasureTheory
open scoped ContDiff
open Jet (smooth adjoint partialGrad partialHess evaluate Triple Second)

namespace Reading
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
  {H : B → X → ℝ} {J : Prolongation B} {O : Set Patch}
  {N M : Patch → ℝ} {P Q R : Patch → X} {x : Patch}
open Potential (Site metric)
variable {π : B →L[ℝ] Site}
variable {z : State B} {g : Curve B}
open Potential (density volumeAt upper At)
variable {F : Potential.Normal.Polynomial} {Ω : Set B}

def tests (π : B →L[ℝ] Site) (J : Prolongation B) (H : B → X → ℝ)
    (O : Set Patch) (z : State B) :=
  Potential.prolongs π J ∧ z.chart.dilation π J O ∧ z.chart.Reads J H O ∧
    (∀ y ∈ O, z.P y ∈ z.chart.fiber y) ∧ z.chart.measures π J H z.P O

theorem observes (a : tests π J H O z) : z.readings J H O :=
  ⟨a.2.2.1,a.2.2.2.1,z.chart.read a.2.1 a.2.2.2.2⟩

theorem genuine (a : tests π J H O z) : physical π J O z := by
  refine ⟨a.1,fun y hy => ?_⟩
  have e := a.2.1.self_of_nhds y hy
  exact ⟨e.1,e.2.1⟩

def invariant (π : B →L[ℝ] Site) (J : Prolongation B) (H : B → X → ℝ)
    (O : Set Patch) (z : State B) :=
  ∀ N, test O N → ∃ f, generates π J O z (fun w => w.energy H N) f ∧
    ∀ᶠ t in 𝓝 0, tests π J H O (f t)

theorem both (a : tests π J H O z) (m : invariant π J H O z)
    (s : spatialAction π J H O z) (hx : x ∈ O) :
    H (z.data x) (z.P x) = 0 ∧ ∀ i, admMomentum (π (z.data x)) z.P x i = 0 := by
  have e : preserved π J H O z := by
    intro N n
    obtain ⟨f,h,p⟩ := m N n
    exact ⟨f,h,p.mono fun _ ht => observes ht⟩
  obtain ⟨u,v⟩ := constraints (observes a) e s hx
  refine ⟨u,fun i => ?_⟩
  rw [← identifyMomentum (genuine a) hx,v]
  rfl

variable [FiniteDimensional ℝ B]
open Potential (OrderTwo scalarSymmetry positiveEnergy canonical)

theorem matched (d : OrderTwo π F H Ω) (op : IsOpen Ω) (sym : scalarSymmetry π H Ω)
    (a : tests π J H O z) (m : invariant π J H O z) (s : spatialAction π J H O z)
    (inside : ∀ x ∈ O, z.data x ∈ Ω)
    (analytic : ∀ x ∈ O, AnalyticOnNhd ℝ (H (z.data x)) (z.chart.fiber x))
    (hx : x ∈ O) (pos : positiveEnergy π H (z.data x))
    (unit : quadratic H (z.data x,axis 6) = volumeAt (π (z.data x)).1 / 2) :
    ∃ g : ℝ, ∃ U : ℝ, 0 < g ∧ ∀ y ∈ O,
      H (z.data y) (z.P y) = canonical (1/(2*g^2)) U (π (z.data y)) (z.P y) ∧
      canonical (1/(2*g^2)) U (π (z.data y)) (z.P y) = 0 ∧
      ∀ i, admMomentum (π (z.data y)) z.P y i = 0 := by
  have q := a.2.2.1
  have p := a.2.2.2.1
  have h := inside x hx
  obtain ⟨g,u,e,_⟩ := d.matchCoupling op sym h pos unit
    (q.connected x hx) (q.zero x hx) (analytic x hx) (p x hx)
  refine ⟨g,F.coefficients.U ((π (z.data x)).1 6),u,?_⟩
  intro y hy
  have r := d.range op
  have b := (d.signs op sym h pos).1.ne'
  have c := d.scalarUnit op sym h unit
  have t := r.normalized op (inside y hy) (q.connected y hy) (q.zero y hy) (analytic y hy)
    (p y hy) sym (by rw [r.constantB op sym h]; exact b)
    (by rw [r.constantC op sym h]; exact c)
  rw [r.constantB op sym h,r.constantU op sym h,e] at t
  obtain ⟨l,j⟩ := both a m s hy
  exact ⟨t,t.symm.trans l,j⟩

end Reading
end Gravity.ClockRecursion
