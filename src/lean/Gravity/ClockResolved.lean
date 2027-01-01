module
public import Gravity.ClockResponse

/-! The comparison of pulse brackets on the physical Fourier modes.
Only the original C and G need symbol extensions on the chart. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockHamilton
open TorusModes SpinChart SpinRealization Filter Set Topology
open scoped ComplexInnerProductSpace ContDiff
attribute [local instance] InnerProductSpace.rclikeToReal
variable {m : ℕ} {R : Set (Modes m)} {H : Modes m → ℝ}
  {T : Slab} {Z : ℝ → Modes m}

open ClockDecode ClockLinearODE ClockPhaseSpace ClockQuadratureTime
variable {profile : TorusScheme.Profile} [TorusScheme.Coding profile]
  {σ P : Type} [Fintype σ] [DecidableEq σ] [TopologicalSpace P]
  (D : SpinContinuum.Device (TorusScheme.chart m) R H)
  (W : ClockBoson.Device σ (Fin D.m) P)

theorem resolve (reg : SmoothNear R H) (sol : Trajectory (TorusScheme.chart m) R H Z T)
    (a : Aligned D W (Z 0)) (inside : ∀ z ∈ R, ‖encode (TorusScheme.chart m) z‖ < 1)
    (p : P) {C G : Modes m → ℝ} (rc : SmoothNear R C) (rg : SmoothNear R G)
    {s : ℝ} (hs : s ∈ T.closed)
    (ec : Represents (TorusScheme.chart m) D.o (W.C p) C (Z s))
    (eg : Represents (TorusScheme.chart m) D.o (W.G p) G (Z s)) :
    ClockSymbol.velocity (SpinRows.scaled W.n W.c) (W.F s p)
        (SpinFourier.point (ClockPackets.centerPoint W.o)) =
      fderiv ℝ (ClockLie.embed (TorusScheme.chart m) D.o) (Z 0)
        (pulled (propagator reg sol) (source H C G) s) := by
  let S := propagator reg sol
  let x := source H C G (Z s)
  have k : S.between s x s = x := S.right hs _
  have e := ClockLie.encoded D W p a (TorusScheme.atlas m).smooth
    (fun t ht => inside _ (sol t ht).1) (fun t ht => (sol t ht).1)
    (fun t ht => canonical reg (sol t ht).1)
    (fun t ht => (smooth reg (sol t ht).1).differentiableAt one_ne_zero)
    (fun _ ht => velocity sol ht) (S.moves s x) hs ec eg
    ((canonical rc (sol s hs).1).self_of_nhds) (canonical rg (sol s hs).1)
    ((smooth rg (sol s hs).1).differentiableAt one_ne_zero) k
  rw [Flow.between,S.init] at e
  exact e

theorem pair (reg : SmoothNear R H) (sol : Trajectory (TorusScheme.chart m) R H Z T)
    (a : Aligned D W (Z 0)) (inside : ∀ z ∈ R, ‖encode (TorusScheme.chart m) z‖ < 1)
    {κ : Type} (p : κ → P) {C G : κ → Modes m → ℝ}
    (rc : ∀ i, SmoothNear R (C i)) (rg : ∀ i, SmoothNear R (G i))
    (ec : ∀ i z, z ∈ R → Represents (TorusScheme.chart m) D.o (W.C (p i)) (C i) z)
    (eg : ∀ i z, z ∈ R → Represents (TorusScheme.chart m) D.o (W.G (p i)) (G i) z)
    (i j : κ) (s t : ℝ) (hs : s ∈ T.closed) (ht : t ∈ T.closed) :
    form (ClockBoson.symplectic σ) (mode W (p i) s) (mode W (p j) t) =
      ⟪(response reg sol (rc i) (rg i)).val s,
        operator ((response reg sol (rc j) (rg j)).val t)⟫ := by
  have e (u : κ) (r : ℝ) (hr : r ∈ T.closed) := resolve D W reg sol a inside (p u)
    (rc u) (rg u) hr (ec u _ (sol r hr).1) (eg u _ (sol r hr).1)
  rw [ClockLie.physicalPair D W (sol _ T.zero).1 (TorusScheme.atlas m).smooth
    (inside _ (sol _ T.zero).1) a _ _ _ _ _ _ (e i s hs) (e j t ht)]
  exact (cutoff 0 m _ _).symm

end Gravity.ClockHamilton
