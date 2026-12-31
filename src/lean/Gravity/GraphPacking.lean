module
public import Gravity.GraphLimit
public import Gravity.TorusMeasurement

/-! The graph register and a disjoint reference label fit in a
power-of-two dimensional output. Padding is constant zero. -/
noncomputable section
@[expose] public section
namespace Gravity.GraphPacking
open GraphInterference GraphProtocol SpinRows
open scoped ComplexInnerProductSpace ComplexConjugate ContDiff

variable (ι : Type) [Fintype ι]
def bits := Fintype.card (Option (Slot ι))
abbrev Register := Fin (2 ^ bits ι)
def place : Option (Slot ι) ↪ Register ι := Classical.choice
  (Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_fin]; exact Nat.lt_two_pow_self.le))

variable {ι} {κ : Type} [LinearOrder ι] [Fintype κ] [DecidableEq κ]

def ref (ι : Type) [Fintype ι] : Row (Register ι) := EuclideanSpace.single (place ι none) 1
def slot (i : Slot ι) : Register ι := place ι (some i)
def pad (v : Slot ι → ℂ) : Row (Register ι) := WithLp.toLp 2 (Function.extend slot v 0)

omit [LinearOrder ι] in
theorem injective : Function.Injective (slot (ι := ι)) :=
  (place ι).injective.comp (Option.some_injective _)

omit [LinearOrder ι] in
theorem placed (v : Slot ι → ℂ) (i : Slot ι) : pad v (slot i) = v i :=
  injective.extend_apply v 0 i

omit [LinearOrder ι] in
theorem missing (v : Slot ι → ℂ) {j : Register ι} (h : j ∉ Set.range slot) : pad v j = 0 :=
  Function.extend_apply' (f := slot) v (0 : Register ι → ℂ) j h

omit [LinearOrder ι] in
theorem first (ι : Type) [Fintype ι] : ‖ref ι‖ = 1 := by
  simp [ref]

omit [LinearOrder ι] in
theorem perpendicular (v : Slot ι → ℂ) : ⟪ref ι,pad v⟫ = 0 := by
  have h : place ι none ∉ Set.range slot := by
    rintro ⟨i,e⟩
    cases (place ι).injective e
  rw [ref,EuclideanSpace.inner_single_left,missing v h,mul_zero]

variable {N : Net ι κ} {s : Setting ι} {z : Pair κ}

theorem unit (h : Ready N s z) : ‖pad (target N s z)‖ = 1 := by
  let v := target N s z
  have e : ⟪pad v,pad v⟫ = 1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,← GraphProtocol.norm h]
    symm
    apply Fintype.sum_of_injective slot injective
    · intro i hi
      rw [missing v hi,zero_mul]
    intro i
    simp only [Pi.star_apply,placed,v]
  have a := InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (pad v)
  rw [e] at a
  change ‖pad v‖ ^ 2 = 1 at a
  change ‖pad v‖ = 1
  nlinarith [norm_nonneg (pad v)]

theorem smooth (h : Ready N s z) :
    ContDiffAt ℝ ∞ (fun x => pad (target N s x)) z := by
  apply (contDiffAt_piLp 2).mpr
  intro j
  by_cases u : j ∈ Set.range slot
  · obtain ⟨i,rfl⟩ := u
    simp only [placed]
    exact GraphProtocol.smooth h i
  simp only [missing _ u]
  exact contDiffAt_const

theorem continuous (h : Ready N s z) : ContinuousAt (output N s) z := by
  apply continuousAt_pi.mpr
  intro i
  apply continuousAt_pi.mpr
  intro j
  exact (GraphProtocol.smooth h i).continuousAt.mul
    (Complex.continuous_conj.continuousAt.comp (GraphProtocol.smooth h j).continuousAt)

end Gravity.GraphPacking
