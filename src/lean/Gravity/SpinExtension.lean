module
public import Gravity.Base

/-! Symplectic spin rows, a filter estimate and the mean constraints. -/
noncomputable section
@[expose] public section
namespace Gravity.SpinExtension

/-- Real coordinates in two complex row directions. -/
structure Row where
  x : ℝ
  y : ℝ
  z : ℝ
  w : ℝ

def omega (v u : Row) : ℝ := 2*(v.x*u.y - v.y*u.x + v.z*u.w - v.w*u.z)

def embed (a b l q p : ℝ) : Row := ⟨a*q, b*p, l*p, 0⟩

def position (h b l : ℝ) (v : Row) := 2*(b*v.x-l*v.w)/h
def momentum (h a : ℝ) (v : Row) := 2*a*v.y/h

theorem form (a b l h q p Q P : ℝ) (cal : 2*a*b = h) :
    omega (embed a b l q p) (embed a b l Q P) = h*(q*P-p*Q) := by
  rw [← cal]
  simp only [omega, embed]
  ring

theorem inverse (a b l h q p : ℝ) (cal : 2*a*b = h) (hh : h ≠ 0) :
    position h b l (embed a b l q p) = q ∧
    momentum h a (embed a b l q p) = p := by
  simp only [position, momentum, embed]
  constructor <;> apply (div_eq_iff hh).mpr <;> rw [← cal] <;> ring

/-- Test the lifted Hamiltonian vector field on *all* variations,
including vectors outside the image of the canonical coordinates.
The inputs u,v are arbitrary position and momentum derivatives. -/
theorem lift {ι : Type} [Fintype ι] (a b l u v : ι → ℝ) (h : ℝ)
    (hh : h ≠ 0) (δ : ι → Row) :
    ∑ i, omega (embed (a i) (b i) (l i) (v i) (-u i)) (δ i) =
      h * ∑ i, (u i * position h (b i) (l i) (δ i) + v i * momentum h (a i) (δ i)) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [omega, embed, position, momentum]
  field_simp
  ring

theorem unique (x y : Row) (test : ∀ v, omega x v = omega y v) : x = y := by
  have h₁ := test ⟨0,1,0,0⟩
  have h₂ := test ⟨1,0,0,0⟩
  have h₃ := test ⟨0,0,0,1⟩
  have h₄ := test ⟨0,0,1,0⟩
  cases x
  cases y
  simp only [omega] at *
  congr 1 <;> linarith

/-- The row variational equation determines both velocities. Neither
coordinate of the velocity is prescribed in the hypothesis. -/
theorem hamiltonian {ι : Type} [Fintype ι] (a b l u v : ι → ℝ) (h : ℝ)
    (hh : h ≠ 0) (cal : ∀ i, 2 * a i * b i = h) (X : ι → Row)
    (test : ∀ δ : ι → Row, ∑ i, omega (X i) (δ i) =
      h * ∑ i, (u i * position h (b i) (l i) (δ i) + v i * momentum h (a i) (δ i))) :
    ∀ i, X i = embed (a i) (b i) (l i) (v i) (-u i) ∧
      position h (b i) (l i) (X i) = v i ∧ momentum h (a i) (X i) = -u i := by
  classical
  intro i
  have hx : X i = embed (a i) (b i) (l i) (v i) (-u i) := by
    apply unique
    intro w
    let δ : ι → Row := fun j => if j = i then w else ⟨0,0,0,0⟩
    have he := (test δ).trans (lift a b l u v h hh δ).symm
    have isolate (Y : ι → Row) : ∑ j, omega (Y j) (δ j) = omega (Y i) w := by
      rw [Finset.sum_eq_single i]
      · simp [δ]
      · intro j _ neq
        simp [δ,neq,omega]
      · simp
    exact (isolate X).symm.trans (he.trans (isolate _))
  rw [hx]
  exact ⟨rfl, inverse _ _ _ _ _ _ (cal i) hh⟩

/-- Trace reversal on an arbitrary covariant component in four dimensions. -/
theorem reverseTwice (x metric trace : ℝ) :
    x-metric*trace/2 - metric*(trace-4*trace/2)/2 = x := by ring

/-- The commutator loses 1/M and the derivative costs M. -/
theorem filterBound (M c d v x y : ℝ) (hm : 0 < M)
    (hx : |x| ≤ c/M*v) (hy : |y| ≤ d*M*v) :
    |x*y| ≤ c*d*v^2 := by
  rw [abs_mul]
  calc
    _ ≤ c/M*v * (d*M*v) :=
      mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)
    _ = _ := by field_simp

/-- Cancellation on one axis and both roots of the mean normal equation.
The variable e includes the energies of all three balanced waves. -/
theorem balance (a K current e : ℝ) (ha : a ≠ 0) (hk : K ≠ 0) (he : 0 < e) :
    let b := -4*current/(K*a)
    let T := Real.sqrt (3*e/2)
    K*a*b/4+current = 0 ∧ 2*T^2/3-e = 0 ∧ 2*(-T)^2/3-e = 0 ∧
    (K*a/4)*(4*T/3) ≠ 0 := by
  dsimp
  have sq := Real.sq_sqrt (show 0 ≤ 3*e/2 by positivity)
  refine ⟨?_, ?_, ?_, ?_⟩
  · field_simp
    ring
  · rw [sq]; ring
  · rw [neg_sq, sq]; ring
  · have ht := Real.sqrt_pos.mpr (show 0 < 3*e/2 by positivity)
    exact mul_ne_zero (div_ne_zero (mul_ne_zero hk ha) (by norm_num))
      (div_ne_zero (mul_ne_zero (by norm_num) ht.ne') (by norm_num))

end Gravity.SpinExtension
