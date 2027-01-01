module
public import Gravity.ClockDegreeSeries
public import Gravity.ClockDegreeInjective

/-! Remove lower coefficients by induction on the actual velocity
derivatives. The comparison uses the same patch, prolongation and
spatial metric for the two Hamiltonians. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockRecursion
open ClockKinetic Filter Topology Set MeasureTheory
open scoped ContDiff
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
variable {H G : B → X → ℝ} {W : Set (B × X)} {b : Patch → B}
variable {Ω : Set B}

structure SectionData (B : Type) [NormedAddCommGroup B] [NormedSpace ℝ B] where
  O : Set Patch
  opened : IsOpen O
  origin : Patch
  inside : origin ∈ O
  b : Patch → B
  smooth : ContDiff ℝ ∞ b
  g : Geometry
  J : Prolongation B

namespace SectionData
variable (q : SectionData B)

/-- A momentum chart about the zero section and the tested configuration
reading. The reading is only required for lapses supported in O. -/
def reads (H : B → X → ℝ) :=
  ∃ W, Domain H W q.b ∧ ∀ N M, test q.O N → test q.O M →
    q.J.configuration H q.b N M (q.g.shift N M) W

theorem regular (h : q.reads H) (x : Patch) : Regular H (q.b x) := by
  obtain ⟨_,a,_⟩ := h
  exact a.regular x

variable [FiniteDimensional ℝ B]

theorem vanishes (h : q.reads H) (g : q.reads G)
    (op : IsOpen Ω) (inside : ∀ x, q.b x ∈ Ω)
    (live : ∃ i, q.g.u q.origin i ≠ 0)
    (k : ℕ) (lower : ∀ j < k+1, ∀ z ∈ Ω, ∀ v, slice (difference H G) j (z,v) = 0)
    (v : X) : slice (difference H G) (k+1) (q.b q.origin,v) = 0 := by
  have a := q.regular h
  have d := q.regular g
  have nil (j) (hj : j < k+1) (x : Patch) (w : X) :
      fderiv ℝ (slice (difference H G) j) (q.b x,w) = 0 := by
    have e : slice (difference H G) j =ᶠ[𝓝 (q.b x,w)] 0 := by
      filter_upwards [(continuous_fst.tendsto (q.b x,w)).eventually
        (op.eventually_mem (inside x))] with y hy
      exact lower j hj y.1 hy y.2
    rw [e.fderiv_eq]
    simp
  have s : q.g.silent (slice (difference H G) (k+1)) q.b q.O := by
    obtain ⟨W,u,r⟩ := h
    obtain ⟨D,l,t⟩ := g
    intro w dw cw N M n m
    exact q.J.firstDifference u l q.smooth n.1 m.1 (q.g.smoothShift n.1 m.1)
      n.2.1 m.2.1 (q.g.compactShift n.2.1 M) (r N M n m) (t N M n m) dw cw (k+1)
      (fun j hj x => nil j hj x (w x))
  rw [q.g.inject q.smooth (fun y w => regularDifference (a y) (d y) w (k+1)) s q.opened q.inside
    (fun y w => parity (a y) (d y) w (k+1)) live v]
  rw [coefficient (a _) (d _),radialOrigin]

end SectionData
end Gravity.ClockRecursion
