module
public import Gravity.ClockTests

/-! The apparatus uses the chosen Hamiltonian of the physical device.
At the finitely many cutoffs where the chart may fail we can use its
fixed unit vector. No such fallback is needed on regular data. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockDecode
open Set Filter Topology ClockBoson SpinRows SpinWave SpinFourier ClockSymbol ClockPackets
open ClockQuadratureTime
open scoped ComplexConjugate ComplexInnerProductSpace
variable {σ τ ι κ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ]
  [Fintype ι] [DecidableEq ι] [Fintype κ]
open SpinChart SpinSymbol SpinRealization
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}
  {C : Chart V τ n} {R : Set V} {H : V → ℝ}
  (D : SpinContinuum.Device C R H) (z : V)

abbrev Excitations (τ : Type) [Fintype τ] := Fin (Fintype.card τ - 1)

def seed (C : Chart V τ n) (z : V) := if ‖encode C z‖ < 1 then row C z else C.e

theorem frame (C : Chart V τ n) (z : V) :
    ∃ U : Row τ ≃ₗᵢ[ℂ] ClockPackets.One (Excitations τ), U (seed C z) = ClockPackets.reference := by
  have h : ‖seed C z‖ = 1 := by
    unfold seed
    split
    · exact chartUnit C ‹_›
    exact C.unit
  have p : 0 < Fintype.card τ := by
    by_contra! k
    let _ := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_le_zero k)
    have e : seed C z = 0 := PiLp.ext fun i => isEmptyElim i
    simp [e] at h
  exact adapted h (by simp [Excitations]; omega)

def unitary (C : Chart V τ n) (z : V) := (frame C z).choose

variable {c : Fin D.m → Fin D.m → Fin D.m → ℝ} {p : Tests (Fin D.m) κ}
  (L : Transport n c D.f p) (pos : 0 < n) (law : LieLaw D.o 1 c)

def apparatus (L : Transport n c D.f p) (pos : 0 < n) (law : LieLaw D.o 1 c) :=
  assembler L (rotate (unitary C z) D.o) (hermitian _ D.ho) (rotatedLaw _ law) pos D.hf

theorem alignment (reg : ‖encode C z‖ < 1) :
    Aligned D (apparatus D z L pos law) z := by
  refine ⟨rfl,rfl,law,?_⟩
  have e : unitary C z (row C z) = ClockPackets.reference := by
    simpa only [unitary,seed,reg,↓reduceIte] using (frame C z).choose_spec
  exact congrArg point (center _ D.o e)

variable [DecidableEq κ]

theorem tests : resolves (apparatus D z L pos law) unitTest :=
  basisTests L _ _ _ _ _

theorem transported (i : κ) (t : ℝ) :
    (apparatus D z L pos law).F t (unitTest i) = L.Y t i :=
  mixUnit _ i

end Gravity.ClockDecode
