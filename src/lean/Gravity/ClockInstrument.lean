module
public import Gravity.ClockResolved

/-! Use the finite symbol extensions of Theorem 1.1 for each physical
constraint and clock-momentum mode. No symbol for the rate is supplied. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockExperiment
open SpinRows SpinWave SpinFourier SpinChart SpinRealization
open ClockDecode ClockQuadratureTime ClockHamilton ClockPhaseSpace ClockCutoff
open TorusModes TorusScheme TorusLimit TorusLegendre TorusDynamical
open Set Filter Topology
open scoped ComplexInnerProductSpace ComplexConjugate
variable {profile : Profile} [Coding profile] {s m : ℕ} {B : Coefficients}
  {α κ : Type} [Fintype κ] [DecidableEq κ]

abbrev band (s : ℕ) (B : Coefficients) (m : ℕ) := domain (system s B) s m

structure Sources (s : ℕ) (B : Coefficients) (m : ℕ) (α : Type) where
  C : Mode × α → Modes m → ℝ
  G : Mode × α → Modes m → ℝ
  regC : ∀ i, SmoothNear (band s B m) (C i)
  regG : ∀ i, SmoothNear (band s B m) (G i)

variable (D : Apparatus s B m) (A : Sources s B m α) (e : κ ↪ Mode × α)

theorem extension {C : Modes m → ℝ} (r : SmoothNear (band s B m) C) :
    ∃ f : Test (Fin D.m), (∀ y, conj (f y) = f y) ∧
      SpinSymbol.Extension (chart m) D.o (band s B m) C f ∧
      ∀ z ∈ band s B m, Represents (chart m) D.o f C z :=
  SpinSymbol.symbol (chart m) D.span (atlas m).smooth (compact _ _ _) (regular _ _ _) r

def channels : Tests (Fin D.m) κ where
  C i := (extension D (A.regC (e i))).choose
  G i := (extension D (A.regG (e i))).choose
  realC i := (extension D (A.regC (e i))).choose_spec.1
  realG i := (extension D (A.regG (e i))).choose_spec.1

def coeff := (SpinExistence.constants D.ho D.span).choose

theorem law : LieLaw D.o 1 (coeff D) := (SpinExistence.constants D.ho D.span).choose_spec

abbrev Dynamics := Transport (SpinContinuum.rows m) (coeff D) D.f (channels D A e)

abbrev Spin (m : ℕ) := Excitations (Sites m)

def instrument (L : Dynamics D A e) (z : Modes m) :=
  apparatus D z L (rowPos m) (law D)

theorem allTests (L : Dynamics D A e) (z : Modes m) :
    resolves (instrument D A e L z) unitTest := tests _ _ _ _ _

theorem cross {Z : ℝ → Modes m} {T : Slab}
    (sol : Trajectory (chart m) (band s B m) (Realization.restricted (resolution s B) m) Z T)
    (L : Dynamics D A e) (i j : κ) (r t : ℝ) (hr : r ∈ T.closed) (ht : t ∈ T.closed) :
    let W := instrument D A e L (Z 0)
    let x := fun k => response ((resolution s B).smooth m) sol (A.regC k) (A.regG k)
    form (ClockBoson.symplectic (Spin m)) (mode W (unitTest i) r) (mode W (unitTest j) t) =
      ⟪(x (e i)).val r,operator ((x (e j)).val t)⟫ := by
  intro W x
  have a : Aligned D W (Z 0) :=
    alignment D _ _ _ _ (regular _ _ _ _ (sol 0 T.zero).1)
  refine ClockHamilton.pair D W ((resolution s B).smooth m) sol a (regular _ _ _)
    unitTest (fun k => A.regC (e k)) (fun k => A.regG (e k)) ?_ ?_ i j r t hr ht
  · intro k z hz
    change Represents _ _ (mix (channels D A e).C (unitTest k)) _ _
    rw [mixUnit]
    exact (extension D (A.regC (e k))).choose_spec.2.2 _ hz
  intro k z hz
  change Represents _ _ (mix (channels D A e).G (unitTest k)) _ _
  rw [mixUnit]
  exact (extension D (A.regG (e k))).choose_spec.2.2 _ hz

end Gravity.ClockExperiment
