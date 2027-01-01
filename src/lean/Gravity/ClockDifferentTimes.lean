module
public import Gravity.ClockSampleBound

/-! Differentiate the comparison identity, once in each time variable.
Only the undifferentiated symplectic form has to be identified. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockQuadratureTime
open Set Filter Topology MeasureTheory
open Matrix
open ClockBoson hiding energy
open scoped ComplexConjugate ComplexInnerProductSpace Matrix
variable {α κ : Type} [Fintype α] [Fintype κ] {a b : ℝ}
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
open ClockHilbert ClockCutoff


theorem unique {g h : ℝ → ℂ} {v w : ℂ} {s : ℝ} (hab : a < b) (hs : s ∈ Icc a b)
    (d : HasDerivAt g v s) (e : HasDerivAt h w s) (eq : ∀ t ∈ Icc a b, g t = h t) :
    v = w := by
  have f : HasDerivWithinAt g w (Icc a b) s := e.hasDerivWithinAt.congr eq (eq s hs)
  rw [← d.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab s hs),
    f.derivWithin (uniqueDiffOn_Icc hab s hs)]

theorem formLeft (J : Matrix α α ℂ) (u : ℝ → α → ℝ) (du v : α → ℝ)
    {s : ℝ} (d : ∀ i, HasDerivAt (fun r => u r i) (du i) s) :
    HasDerivAt (fun r => form J (u r) v) (form J du v) s := by
  unfold form
  apply HasDerivAt.const_mul
  apply HasDerivAt.fun_sum
  intro k _
  apply HasDerivAt.mul_const
  apply HasDerivAt.fun_sum
  exact fun i _ => (d i).ofReal_comp.mul_const _

theorem formRight (J : Matrix α α ℂ) (u : ℝ → α → ℝ) (du v : α → ℝ)
    {s : ℝ} (d : ∀ i, HasDerivAt (fun r => u r i) (du i) s) :
    HasDerivAt (fun r => form J v (u r)) (form J v du) s := by
  unfold form
  apply HasDerivAt.const_mul
  apply HasDerivAt.fun_sum
  exact fun k _ => (d k).ofReal_comp.const_mul _

variable [NormedSpace ℝ F]

def jet {E : Type*} [Zero E] (a b : ℝ) (x dx : ℝ → E) (k : Bool) (s : ℝ) :=
  if k then x s else if a = b then 0 else dx s

theorem extend (hab : a ≤ b) (J : Matrix α α ℂ) (B : F →L[ℂ] F)
    (u du v dv : ℝ → α → ℝ) (x dx y dy : ℝ → F)
    (hu : ∀ i s, HasDerivAt (fun r => u r i) (du s i) s)
    (hv : ∀ i s, HasDerivAt (fun r => v r i) (dv s i) s)
    (hx : ∀ s ∈ Icc a b, HasDerivAt x (dx s) s)
    (hy : ∀ s ∈ Icc a b, HasDerivAt y (dy s) s)
    (eq : ∀ s t, s ∈ Icc a b → t ∈ Icc a b → form J (u s) (v t) = ⟪x s,B (y t)⟫)
    (k l : Bool) {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    form J (jet a b u du k s) (jet a b v dv l t) =
      ⟪jet a b x dx k s,B (jet a b y dy l t)⟫ := by
  rcases hab.eq_or_lt with rfl|hlt
  · cases k <;> cases l <;> simp [jet,form]
    exact eq s t hs ht
  have first (r : ℝ) (hr : r ∈ Icc a b) :
      form J (jet a b u du k s) (v r) = ⟪jet a b x dx k s,B (y r)⟫ := by
    cases k
    · simp only [jet,Bool.false_eq_true,↓reduceIte,hlt.ne]
      have h := (hx s hs).inner ℂ (hasDerivAt_const s (B (y r)))
      simp only [inner_zero_right,zero_add] at h
      exact unique hlt hs (formLeft J u _ _ (fun i => hu i s)) h
        (fun z hz => eq z r hz hr)
    exact eq s r hs hr
  cases l
  · rw [show jet a b v dv false t = dv t by simp [jet,hlt.ne],
        show jet a b y dy false t = dy t by simp [jet,hlt.ne]]
    have w : HasDerivAt (fun r => B (y r)) (B (dy t)) t :=
      (B.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt _ (hy t ht)
    have h := (hasDerivAt_const t (jet a b x dx k s)).inner ℂ w
    simp only [inner_zero_left,add_zero] at h
    exact unique hlt ht (formRight J v (dv t) (jet a b u du k s) (fun i => hv i t)) h first
  exact first t ht

theorem nullJet (hab : a ≤ b) (B : F →L[ℂ] F)
    (x dx y dy : ℝ → F)
    (hx : ∀ s ∈ Icc a b, HasDerivAt x (dx s) s)
    (hy : ∀ s ∈ Icc a b, HasDerivAt y (dy s) s)
    (eq : ∀ s t, s ∈ Icc a b → t ∈ Icc a b → ⟪x s,B (y t)⟫ = 0)
    (k l : Bool) {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    ⟪jet a b x dx k s,B (jet a b y dy l t)⟫ = 0 := by
  have h := extend hab (0 : Matrix Unit Unit ℂ) B 0 0 0 0 x dx y dy
    (fun _ r => hasDerivAt_const r 0) (fun _ r => hasDerivAt_const r 0) hx hy
    (fun r z hr hz => by simp [eq r z hr hz,form]) k l hs ht
  simpa [form] using h.symm

end Gravity.ClockQuadratureTime
