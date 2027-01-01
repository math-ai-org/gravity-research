module
public import Gravity.ClockFamilyVelocity

/-! Uniform symbol transport over a compact set of tests. The
Hamiltonian vector field and the pullback use the same row bracket. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockBall
open Filter Set Topology
open scoped ContDiff
open SpinFourier SpinRows SpinWave ClockSymbol ClockFlow
open scoped ComplexConjugate
variable {ι P : Type} [Fintype ι] [NormedAddCommGroup P] [NormedSpace ℝ P]
  (c : ι → ι → ι → ℝ) (H : Test ι) (C G : Symbols ι P)

variable [DecidableEq ι]

theorem family (h : HasCompactSupport H) :
    ∃ X : ℝ → Space ι → Space ι, Solves (velocity c H) X ∧
      ∃ F : ℝ → P → Test ι, Continuous (Function.uncurry F) ∧
        ∀ t p x, F t p x = combined c H C G p (X t x) := by
  let v := velocity c H
  have d : ContDiff ℝ ∞ v := regularVelocity _ _
  have k : HasCompactSupport v := compactVelocity h
  obtain ⟨X,q⟩ := ClockFlow.existsFlow d k
  obtain ⟨S,l,b⟩ := supported c H C G h
  have u := l.union (show IsCompact (tsupport v) from k)
  let f := fun (r : ℝ × P) => ⇑(combined c H C G r.2) ∘ X r.1
  have j (r : ℝ × P) : tsupport (f r) ⊆ S ∪ tsupport v := by
    apply closure_minimal _ u.isClosed
    intro x hx
    by_cases e : v x = 0
    · change combined c H C G r.2 (X r.1 x) ≠ 0 at hx
      rw [q.fixed d _ e] at hx
      exact Or.inl (b _ (subset_closure hx))
    exact Or.inr (subset_closure e)
  have a (r) : HasCompactSupport (f r) :=
    u.of_isClosed_subset (isClosed_tsupport _) (j r)
  have r (y) : ContDiff ℝ ∞ (f y) :=
    ((combined c H C G y.2).smooth ⊤).comp (ClockFlow.spatial q d k _)
  have sm : ContDiff ℝ ∞ (Function.uncurry f) :=
    (smoothCombined c H C G).comp ((contDiff_snd.comp contDiff_fst).prodMk
      ((ClockFlow.smooth q d k).comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)))
  let Y := fun y => (a y).toSchwartzMap (r y)
  exact ⟨X,q,fun t p => Y (t,p),ClockFlow.regular (F := Y) u j sm,fun _ _ _ => rfl⟩

open ClockBoson ClockPackets
variable {σ : Type} [Fintype σ] [DecidableEq σ]

def assemble {n : ℕ} (o : ι → Op (ClockPackets.One σ)) (ho : ∀ i, IsSelfAdjoint (o i))
    (law : LieLaw o 1 c) (pos : 0 < n) (real : ∀ z, conj (H z) = H z)
    (h : HasCompactSupport H) {K : Set P} (k : IsCompact K) :
    Device σ ι P :=
  let f := family (scaled n c) H C G h
  let q := f.choose_spec.1
  let l := f.choose_spec.2
  { n := n
    positive := pos
    o := o
    c := c
    self := ho
    law := law
    H := H
    realH := real
    K := K
    compact := k
    C := C.op
    G := G.op
    realC := C.real
    realG := G.real
    continuousG := symbolsContinuous G
    X := f.choose
    start := q.start
    group := q.group (regularVelocity _ _)
    velocityAtZero := fun z => by simpa only [q.start] using q.ode 0 z
    F := l.choose
    regular := l.choose_spec.1
    pull := l.choose_spec.2 }

end Gravity.ClockBall
