module
public import Gravity.TorusPropagation

/-! At a harmonic background the quadratic term of the gauge correction
has zero first variation. Its normal projections fix all four missing
Cauchy derivatives on the slice where a pulse is inserted. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockWave
open HarmonicJets (Index Vec Two)
open TorusSpacetime (Field)
open TorusParseval (Torus)
open TorusPartial TorusRicci TorusCarrier TorusEinstein TorusRecovery
open TorusBianchi TorusCoordinateField TorusUniform Set Filter Topology
variable {X : Field} {I : Set ℝ} {T : Slab} {N : ℝ → Torus → ℝ}
  {β : ℝ → Torus → TorusADM.Shift} {u : Index → Event → ℝ} {s t : ℝ}

def correction (u : Index → Event → ℝ) (p : Event) : Two :=
  fun i j => (diff j (u i) p + diff i (u j) p) / 2

def constraint (X : Field) (N : ℝ → Torus → ℝ) (β : ℝ → Torus → TorusADM.Shift)
    (u : Index → Event → ℝ) (t : ℝ) (z : Torus) :=
  projection (normal (N t z) (β t z)) (reverse (G X (t,z)) (correction u (t,z)))

theorem initial (a : SplitField I X N β) (hs : s ∈ I) (r : ∀ i, At (u i) s)
    (h : ∀ z i, u i (s,z) = 0) (c : ∀ z i, constraint X N β u s z i = 0)
    (z : Torus) (i : Index) : state (u i) (s,z) = 0 := by
  let b : Vec := fun j => diff 0 (u j) (s,z)
  have e (j k : Index) : diff j (u k) (s,z) = if j = 0 then b k else 0 := by
    cases j using Fin.cases with
    | zero => simp [b]
    | succ j =>
      rw [diffAlong ((r k).smooth z)]
      have l : (fun v => u k (line (s,z) j.succ v)) = fun _ => 0 := funext fun _ => h _ k
      simp [l]
  have q : correction u (s,z) = temporal b := by
    funext j k
    rw [correction,e,e,add_comm,temporal]
  have v : b i = 0 := by
    apply normalVelocity b (TorusTetrad.symmetry _) (a s hs z) i
    rw [← q]
    exact c z i
  exact Prod.ext (h z i) (funext fun j => by
    change diff j (u i) (s,z) = 0
    rw [e,v,ite_self])

theorem propagate (reg : Region I X) (a : SplitField I X N β) (sub : T.closed ⊆ I)
    (r : ∀ t ∈ I, ∀ i, At (u i) t)
    (wave : ∀ p : Event, p.1 ∈ T.core → ∀ i, linearWave X (u i) p)
    (hs : s ∈ T.closed) (h : ∀ z i, u i (s,z) = 0)
    (c : ∀ z i, constraint X N β u s z i = 0)
    (ht : t ∈ T.closed) (z : Torus) (i : Index) :
    u i (t,z) = 0 ∧ constraint X N β u t z i = 0 := by
  have zero (k : Index) := TorusUniqueness.fromSlice reg a sub
    (fun y hy => r y hy k) (fun p hp => wave p hp k) hs
    (fun w => initial a (sub hs) (r _ (sub hs)) h c w k) t ht z
  have d (i j : Index) : diff i (u j) (t,z) = 0 :=
    congrFun (congrArg Prod.snd (zero j)) i
  exact ⟨congrArg Prod.fst (zero i),by
    simp [constraint,projection,reverse,TorusEinstein.trace,correction,d]⟩

end Gravity.ClockWave
