module
public import Gravity.ClockCurvedLapse

/-! Weak closure on local analytic solutions, using the Euler derivative
of the smeared density in each normal frame. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockKinetic
open MeasureTheory Filter Topology Set
open scoped ContDiff

namespace Jet

theorem symmForce (f : X → ℝ) (b c e : ℝ) (x : X) (u n : I → ℝ) (H : Matrix3) :
    force f b c e x u n (symm H) = force f b c e x u n H := by
  rw [forceFormula,forceFormula]
  have s : (∑ i, ∑ j, R f b e i j x * H j i) = ∑ i, ∑ j, R f b e i j x * H i j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      by rw [swapR f b e _ j i]
  simp only [symm,← mul_div_assoc,mul_add,Finset.sum_add_distrib,← Finset.sum_div,s]
  ring

end Jet

namespace Chart
variable (q : Chart) (f : X → ℝ) (b c e : ℝ)
open Jet (Background velocity)

structure Frames where
  p : Patch → Background
  a : ∀ x, (p x).Fiber
  grad : ∀ x, ((p x).w 0).1.2 = q.grad x

def representative (N : Patch → ℝ) (x : Patch) :=
  (Jet.realize (N x) (q.gradient N x) (fun j i => q.hessian N x i j)).choose

def derivative (r : q.Frames) (N : Patch → ℝ) (x : Patch) :=
  Background.eulerDensity b c e (velocity f (q.mom x)) (V f (q.mom x))
    (r.a x) (q.representative N x) 0

def functionalPair (r : q.Frames) (N M : Patch → ℝ) :=
  ∫ x, q.density x * q.derivative f b c e r N x * M x -
    q.density x * q.derivative f b c e r M x * N x

def fixedPart (r : q.Frames) (x : Patch) :=
  Background.rest b c e (velocity f (q.mom x)) (V f (q.mom x)) (r.a x)

theorem functionalDerivative (r : q.Frames) (N : Patch → ℝ) (x : Patch) :
    let k := velocity f (q.mom x)
    let v := V f (q.mom x)
    let m := q.representative N x
    (∀ η, Jet.smooth η → HasCompactSupport η →
      HasDerivAt (Background.smeared b c e k v (r.a x) m η)
        (∫ y, Background.eulerDensity b c e k v (r.a x) m y * η y) 0) ∧
    q.density x * q.derivative f b c e r N x =
      q.derivativeAt f b c e (fun y => ((r.p y).w 0).2) (q.fixedPart f b c e r) N x := by
  obtain ⟨s,h,t,g,m⟩ : Jet.Realizes (q.representative N x) (N x) (q.gradient N x)
      (fun j i => q.hessian N x i j) := (Jet.realize _ _ _).choose_spec
  obtain ⟨d,a⟩ := Background.reading b c e (velocity f (q.mom x)) (V f (q.mom x)) (r.a x) s h
  refine ⟨d,?_⟩
  rw [derivative,a,t,g,m,r.grad,derivativeAt]
  simp only [Jet.onJet,Jet.inFrame,Jet.variation,Jet.symmForce,fixedPart]

theorem functionalEq (r : q.Frames) (N M : Patch → ℝ) :
    q.functionalPair f b c e r N M =
      q.canonical f b c e (fun y => ((r.p y).w 0).2) (q.fixedPart f b c e r) N M := by
  apply integral_congr_ae
  filter_upwards with x
  rw [(q.functionalDerivative f b c e r N x).2,(q.functionalDerivative f b c e r M x).2]

end Chart

theorem fromFunctional {Ω : Set X} (op : IsOpen Ω) (con : IsPreconnected Ω) (hz : 0 ∈ Ω)
    {f : X → ℝ} (reg : AnalyticOnNhd ℝ f Ω)
    (even : ∀ᶠ x in 𝓝 (0 : X), f (-x) = f x)
    (nd : Function.Injective (fderiv ℝ (fderiv ℝ f) 0))
    {b c e U : ℝ} (hc : c ≠ 0)
    (weak : ∀ q : Chart, q.solution Ω f b c e U →
      ∃ r, ∀ N M,
      test q.patch N → test q.patch M → q.functionalPair f b c e r N M = 0)
    (live : ∃ q : Chart, q.solution Ω f b c e U ∧ V f q.center ≠ 0 ∧ ∃ i, q.slope i ≠ 0) :
    e = 0 ∧ b ≠ 0 ∧ ∃ A Z : ℝ, A ≠ 0 ∧ Z ≠ 0 ∧ b*A = -2*c*Z ∧
      (∀ x ∈ Ω, f x = f 0 + kinetic A Z x) ∧
      (∀ (q : Chart) (g : Chart.Metric) (φ : Patch → ℝ),
        (∀ x ∈ q.patch, q.geometric g φ x) → (∀ x ∈ q.patch, q.mom x ∈ Ω) →
        ∀ r N M, test q.patch N → test q.patch M →
          q.functionalPair f b c e r N M = b*A * ∫ x, q.spatial φ (Y N M) x) ∧
      (0 < Z → c < 0 → 0 < b*A ∧ (0 < A → 0 < b) ∧ Real.sqrt (b*A)^2 = b*A) := by
  have silent (q : Chart) (s : q.solution Ω f b c e U) :
      ∃ S Z, ∀ N M, test q.patch N → test q.patch M → q.canonical f b c e S Z N M = 0 := by
    obtain ⟨r,h⟩ := weak q s
    exact ⟨_,_,fun N M n m => (q.functionalEq f b c e r N M).symm.trans (h N M n m)⟩
  obtain ⟨he,hb,A,Z,ha,hz',balance,law,shift,sign⟩ :=
    fromDensity op con hz reg even nd hc silent live
  refine ⟨he,hb,A,Z,ha,hz',balance,law,?_,sign⟩
  intro q g φ geom mom r N M n m
  exact (q.functionalEq f b c e r N M).trans (shift q g φ geom mom _ _ N M n m)

end Gravity.ClockKinetic
