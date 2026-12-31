module
public import Gravity.Base
public import Mathlib.Basic.Complex.Basic

/-! Appendix H. Operational selection rules and counterexamples.
The filter support argument, continuity, the uniform network bounds
and the spacetime reduction are written arguments. -/
noncomputable section
@[expose] public section
namespace Gravity.Composition

/-- After the filter and permutation tests every label has the same
occupation. The two-port occupation count fixes the local dimension. -/
theorem twoPorts (d : ℕ) (hd : 1 < d) (w : Fin d → ℕ)
    (equal : ∀ i j, w i = w j) (ports : ∑ i, w i = 2) : d = 2 := by
  let j : Fin d := ⟨0, by omega⟩
  have total : d * w j = 2 := by
    calc
      _ = ∑ _i : Fin d, w j := by simp
      _ = ∑ i : Fin d, w i := Finset.sum_congr rfl fun i _ => equal j i
      _ = 2 := ports
  have h : w j ≠ 0 := by
    intro h
    simp [h] at total
  have le : d ≤ d * w j := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero h)
  omega

/-- Two preparations can be mixed before erasure of the record label.
Here the rows x+y and x-y have twice the intensity of the original pair. -/
theorem polarAdd {V : Type} [AddCommGroup V] (f : V → ℝ)
    (even : ∀ x, f (-x) = f x)
    (mix : ∀ x y, f (x+y) + f (x-y) = 2*f x + 2*f y)
    (x y z : V) :
    f (x+z+y) - f (x+z-y) =
      (f (x+y) - f (x-y)) + (f (z+y) - f (z-y)) := by
  have a := mix (x+y) z
  have b := mix (x-y) z
  have c := mix (z+y) x
  have d := mix (z-y) x
  rw [show x+y+z = x+z+y by abel] at a
  rw [show x-y+z = x+z-y by abel] at b
  rw [show z+y+x = x+z+y by abel, show z+y-x = -(x-y-z) by abel, even] at c
  rw [show z-y+x = x+z-y by abel, show z-y-x = -(x+y-z) by abel, even] at d
  linarith

/-- With no reading on either unpaired arm and no phase reference
between the transport and the scalar, only the cross term and the
pure scalar term remain. -/
theorem oneRecord {V : Type} [AddCommGroup V] (f : V → ℝ)
    (mix : ∀ x y, f (x+y) + f (x-y) = 2*f x + 2*f y)
    (r z u : V) (left : f r = 0) (right : f z = 0)
    (erase : f (r+z+u) = f (r+z-u)) :
    f (r+z+u) = (f (r+z) - f (r-z))/2 + f u := by
  linarith [mix r z, mix (r+z) u]

/-- Merging a pure return with a record carrying the scalar slope.
This is an additional experiment at the same cell. -/
theorem merge {Z U : Type} [AddCommGroup Z] [Zero U] (F : Z → U → ℝ)
    (test : ∀ x y u, F (x+y) u = F x u + F y 0) :
    (∀ x y, F (x+y) 0 = F x 0 + F y 0) ∧
    (∀ x u, F x u = F 0 u + F x 0) := by
  exact ⟨fun x y => test x y 0, fun x u => by simpa using test 0 x u⟩

/-- The two null tests in a coordinate plane fix the mixed entry
and its spatial diagonal relative to the temporal diagonal. -/
theorem axial (a b c : ℝ) (pos : a+2*b+c = 0) (neg : a-2*b+c = 0) :
    b = 0 ∧ c = -a := by constructor <;> linarith

/-- Apply to each spatial pair. Together the three pairs use the
six axial tests and three tests with spatial components 3/5, 4/5. -/
theorem nullPair (a b c d e f : ℝ)
    (ip : a+2*b+d = 0) (im : a-2*b+d = 0)
    (jp : a+2*c+f = 0) (jm : a-2*c+f = 0)
    (mixed : 25*a+30*b+40*c+9*d+24*e+16*f = 0) :
    b = 0 ∧ c = 0 ∧ d = -a ∧ f = -a ∧ e = 0 := by
  obtain ⟨hb, hd⟩ := axial a b d ip im
  obtain ⟨hc, hf⟩ := axial a c f jp jm
  exact ⟨hb, hc, hd, hf, by linarith⟩

/-- Sum of the first n powers of the internal return block. -/
def history {A : Type} [Ring A] (D : A) : ℕ → A
  | 0 => 0
  | n+1 => history D n + D^n

/-- Sum of internal histories reaching the n external output bins. -/
def train {A : Type} [Ring A] (D : A) : ℕ → A
  | 0 => 0
  | n+1 => train D n + history D n

theorem historyId {A : Type} [Ring A] (D : A) (n : ℕ) :
    history D n * (1-D) = 1-D^n := by
  induction n with
  | zero => simp [history]
  | succ n ih =>
    rw [history, add_mul, ih, mul_sub (D^n), mul_one, pow_succ]
    abel

/-- Finite train identity before any resolvent or spectral assumption.
The ring may be a matrix ring. -/
theorem trainId {A : Type} [Ring A] (D : A) (n : ℕ) :
    train D n * (1-D)^2 = (n : A)*(1-D) - 1 + D^n := by
  induction n with
  | zero => simp [train]
  | succ n ih =>
    rw [train, add_mul, ih, pow_two, ← mul_assoc (history D n), historyId,
      sub_mul, one_mul, mul_sub (D^n), mul_one, pow_succ, Nat.cast_succ, add_mul, one_mul]
    abel

/-- Scalar normal momentum p = -2 P' y and the negative spatial
derivative -2 P' w always give the same displacement bracket. -/
theorem scalarBracket (y w slope : ℝ) :
    y * (-(2*slope*w)) = (-2*slope*y)*w := by ring

/-- A common characteristic cone on all backgrounds implies the
canonical scalar with the given two normalizations. The tested null
directions have nonzero contraction t with the background. -/
theorem commonCone (P p r : ℝ → ℝ)
    (first : ∀ x, HasDerivAt P (p x) x) (second : ∀ x, HasDerivAt p (r x) x)
    (test : ∀ x, ∃ t : ℝ, t ≠ 0 ∧ 2*r x*t^2 = 0)
    (vac : P 0 = 0) (cal : p 0 = -(1/2)) :
    P = fun x => -x/2 := by
  have constant : p = fun _ => -(1/2) := by
    apply Gravity.primitive (d := fun _ => 0) _ (fun x => hasDerivAt_const x _) cal
    intro x
    obtain ⟨t, ht, h⟩ := test x
    have hz : r x = 0 := by
      rcases mul_eq_zero.mp h with h | h
      · linarith
      · exact False.elim ((pow_ne_zero 2 ht) h)
    simpa [hz] using second x
  apply Gravity.primitive (d := p) first
  · intro x
    rw [constant]
    simpa [neg_div] using ((hasDerivAt_id' x).neg.div_const 2)
  · simp [vac]

/-- A coherent return with scalar amplitude d(y) adds d²/8. At a
zero with derivative of magnitude two the energy agrees with the
free theory while the velocity Hessian doubles. -/
theorem contact (d u : ℝ → ℝ) (smooth : ∀ y, HasDerivAt d (u y) y)
    (du : DifferentiableAt ℝ u 1) (value : d 1 = 0) (slope : u 1 ^ 2 = 4) :
    let L := fun y : ℝ => y^2/2 + d y^2/8
    let p := fun y : ℝ => y + d y * u y / 4
    (∀ y, HasDerivAt L (p y) y) ∧ p 1 = 1 ∧ p 1 - L 1 = 1/2 ∧
    HasDerivAt p 2 1 := by
  dsimp
  refine ⟨?_, by simp [value], by rw [value]; norm_num, ?_⟩
  · intro y
    convert (((hasDerivAt_id' y).pow 2).div_const 2).add
      (((smooth y).pow 2).div_const 8) using 1
    norm_num
    ring
  · convert (hasDerivAt_id' (1 : ℝ)).add
      (((smooth 1).mul du.hasDerivAt).div_const 4) using 1
    simp [value, ← pow_two, slope]
    norm_num

/-- For every positive integer power in the paper, the homogeneous
source vanishes at unit speed with the required squared slope. -/
theorem sourceSlope (m : ℕ) :
    let d := fun y : ℝ => (-y^2)^m * (1-y^2)
    d 1 = 0 ∧ (deriv d 1)^2 = 4 := by
  dsimp
  constructor
  · simp
  · have h := (hasDerivAt_id' (1 : ℝ)).pow 2
    have diff := ((h.neg.pow m).mul ((hasDerivAt_const (1 : ℝ) 1).sub h)).deriv
    change deriv ((-(fun x : ℝ => x) ^ 2) ^ m * ((fun _ => (1 : ℝ)) - (fun x => x) ^ 2)) 1 ^ 2 = _
    rw [diff]
    norm_num [mul_pow]
    clear diff
    induction m with
    | zero => simp
    | succ m ih => rcases ih with hm | hm <;> simp [pow_succ, hm]

/-- At equal constrained initial data the two proper accelerations
differ for nonzero expansion. -/
theorem split (H a b : ℝ) (h : H ≠ 0) (free : a = -3*H)
    (extra : 2*b = -3*H) : a ≠ b := by
  intro same
  apply h
  linarith

/-- Difference of the two raw readings on eᵢ ± i eⱼ, with w = Kᵢⱼ.
The two diagonal terms cancel. -/
def contrast (w : ℂ) : ℝ :=
  ((Complex.I*w - Complex.I*star w) - (-Complex.I*w + Complex.I*star w)).re

theorem contrastValue (w : ℂ) : contrast w = -4*w.im := by
  simp [contrast]
  ring

/-- Raw expectation on a two-mode input (1,z) in positions i,j. -/
def pairReading {ι : Type} (K : ι → ι → ℂ) (i j : ι) (z : ℂ) : ℝ :=
  (K i i + K i j*z + star z*(K j i + K j j*z)).re

theorem phaseDifference {ι : Type} (K : ι → ι → ℂ)
    (herm : ∀ i j, K j i = star (K i j)) (i j : ι) :
    pairReading K i j Complex.I - pairReading K i j (-Complex.I) =
      contrast (K i j) := by
  unfold pairReading contrast
  rw [herm i j]
  simp
  ring

/-- A single pair of readings per unordered pair suffices. The reference
matrix R is calibrated on real inputs before the phase test. -/
theorem phaseCalibration {ι : Type} [LinearOrder ι] (K : ι → ι → ℂ) (R : ι → ι → ℝ)
    (herm : ∀ i j, K j i = star (K i j)) (measured : ∀ i j, (K i j).re = R i j) :
    (∀ i j, i < j → pairReading K i j Complex.I = pairReading K i j (-Complex.I)) ↔
    ∀ i j, K i j = (R i j : ℂ) := by
  have eqPhase (i j : ι) : (pairReading K i j Complex.I = pairReading K i j (-Complex.I)) ↔
      -4*(K i j).im = 0 := by rw [← sub_eq_zero, phaseDifference K herm, contrastValue]
  simp_rw [eqPhase]
  constructor
  · intro test i j
    apply Complex.ext (measured i j)
    rw [Complex.ofReal_im]
    have both := congrArg Complex.im (herm i j)
    change (K j i).im = -(K i j).im at both
    rcases lt_trichotomy i j with lt | eq | gt
    · linarith [test i j lt]
    · subst j
      linarith
    · linarith [test j i gt]
  · intro known i j _
    rw [known]
    simp

/-- The same real polynomial 2z + z² can give different Schur readings.
The imaginary off-diagonal entry is visible to the phase test. -/
theorem hiddenPhase (a z : ℝ) :
    let w : ℂ := 1 + Complex.I * a
    (w*z + z*star w + (z : ℂ)^2).re = 2*z + z^2 ∧
    -(w*star w).re/2 = -(1+a^2)/2 ∧ contrast w = -4*a := by
  dsimp
  rw [contrastValue]
  simp [pow_two]
  ring

/-- In the vacuum trace equation n = p-1 and A = (p-2)α.
The negative root occurs precisely for even n. -/
theorem vacuumRoots (n : ℕ) (hn : n ≠ 0) (x r A B : ℝ) (hr : 0 < r)
    (ha : 0 < A) (cal : A*r^n = B) :
    x*(A*x^n-B) = 0 ↔ x = 0 ∨ x = r ∨ (Even n ∧ x = -r) := by
  rw [mul_eq_zero, sub_eq_zero, ← cal, mul_right_inj' ha.ne']
  apply or_congr_right
  constructor
  · intro eq
    rcases le_or_gt 0 x with hx | hx
    · exact Or.inl ((pow_left_inj₀ hx hr.le hn).mp eq)
    · have ev : Even n := by
        rcases Nat.even_or_odd n with h | h
        · exact h
        · have pos : 0 < (-x)^n := pow_pos (neg_pos.mpr hx) n
          rw [h.neg_pow, eq] at pos
          linarith [pow_pos hr n]
      have h := (pow_left_inj₀ (neg_nonneg.mpr hx.le) hr.le hn).mp
        ((ev.neg_pow x).trans eq)
      exact Or.inr ⟨ev, by linarith⟩
  · rintro (rfl | ⟨ev, rfl⟩)
    · rfl
    · exact ev.neg_pow _

/-- Trace of the affine metric equation for f(x) = Bx + αx^(n+1). -/
theorem vacuumTrace (n : ℕ) (hn : n > 1) (x r α B : ℝ) (hr : 0 < r)
    (ha : 0 < α) (cal : ((n:ℝ)-1)*α*r^n = B) :
    x*(B+α*((n:ℝ)+1)*x^n)-2*(B*x+α*x^(n+1)) = 0 ↔
    x = 0 ∨ x = r ∨ (Even n ∧ x = -r) := by
  have hp : (1:ℝ) < n := by exact_mod_cast hn
  rw [← vacuumRoots n (by omega) x r _ B hr (mul_pos (sub_pos.mpr hp) ha) cal,
    pow_succ]
  ring_nf

end Gravity.Composition
