module
public import Gravity.ClockWaveEuler

/-! Linear evolution on a transverse polarization and the scalar.
The offset u may be nonzero. Only the principal speed is compared. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockKinetic.Waves
open Filter Topology Set MeasureTheory
open scoped ContDiff
variable {A Z b c U : ℝ} {Ω : Set X} {f : X → ℝ}
  {h p l k s w : ℝ}

namespace Slice
variable (v : Slice) (x A Z b c u : ℝ)

theorem push :
    v.force (second A Z b c u) x = 4*b*deriv (deriv v.h) x + 2*u*v.h x := by
  have h : Differentiable ℝ v.h := v.dh.differentiable (by simp)
  have l : v.dL (second A Z b c u) = deriv (v.dK (second A Z b c u)) := by
    funext y
    have t : v.dK (second A Z b c u) = fun z => -4*b*v.h z :=
      funext fun z => highest _ z _ _ _ _ _
    rw [t,deriv_const_mul _ (h y),first]
  rw [force,l,position]
  ring

theorem drive : v.source (second A Z b c u) x = -2*c*deriv (deriv v.φ) x := by
  have h : DifferentiableAt ℝ (deriv v.φ) x :=
    (v.dφ.of_le (m := 2) (by simp)).differentiable_deriv_two _
  have e : v.dW (second A Z b c u) = fun y => -2*c*deriv v.φ y :=
    funext fun y => gradient _ y _ _ _ _ _
  rw [source,e,deriv_const_mul _ h]

end Slice

def evolves (E : Energy) (v : ℝ → Slice) (I : Set ℝ) :=
  ∀ t ∈ I, ∀ x,
    HasDerivAt (fun y => (v y).h x) ((v t).dP E x) t ∧
    HasDerivAt (fun y => (v y).p x) ((v t).force E x) t ∧
    HasDerivAt (fun y => (v y).φ x) ((v t).dS E x) t ∧
    HasDerivAt (fun y => (v y).s x) ((v t).source E x) t

def propagates (E : Energy) (σ m : ℝ) :=
  ∀ (v : ℝ → Slice) (I : Set ℝ), IsOpen I → evolves E v I →
    ∀ t ∈ I, ∀ x,
      deriv (deriv (fun y => (v y).h x)) t =
        σ*deriv (deriv (v t).h) x + m*(v t).h x ∧
      deriv (deriv (fun y => (v y).φ x)) t = σ*deriv (deriv (v t).φ) x

theorem motion (e : b*A = -2*c*Z) (u : ℝ) :
    propagates (second A Z b c u) (b*A) (A*u/2) := by
  intro v I o g t h x
  have a : deriv (fun y => (v y).h x) =ᶠ[𝓝 t] fun y => A / 4 * (v y).p x := by
    filter_upwards [o.mem_nhds h] with y hy
    rw [(g y hy x).1.deriv,Slice.tensorSpeed]
  have d : deriv (fun y => (v y).φ x) =ᶠ[𝓝 t] fun y => Z * (v y).s x := by
    filter_upwards [o.mem_nhds h] with y hy
    rw [(g y hy x).2.2.1.deriv,Slice.scalarSpeed]
  obtain ⟨_,k,_,l⟩ := g t h x
  constructor
  · rw [a.deriv_eq,(k.const_mul (A/4)).deriv,Slice.push]
    ring
  rw [d.deriv_eq,(l.const_mul Z).deriv,Slice.drive,e]
  ring

end Gravity.ClockKinetic.Waves
