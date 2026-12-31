module

public import Gravity.Base

noncomputable section

@[expose] public section

namespace Gravity.Information
open Real Filter Topology Matrix

/-- Solve the continuous functional equation on the positive half-line.
The input is the gap as a function of the eigenvalue ratio. -/
theorem logGap (f : ℝ → ℝ) (hc : Continuous fun x => f (exp x))
    (ha : ∀ r s : ℝ, 0 < r → 0 < s → f (r*s) = f r + f s)
    (x : ℝ) (hx : 0 < x) : f x = log x * f (exp 1) := by
  let F : ℝ →+ ℝ := {
    toFun := fun t => f (exp t)
    map_zero' := by simpa using ha 1 1 (by norm_num) (by norm_num)
    map_add' := fun r s => by rw [exp_add, ha _ _ (exp_pos _) (exp_pos _)] }
  have h := map_real_smul F hc (log x) 1
  simpa [F, smul_eq_mul, exp_log hx] using h

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def comm (A B : Matrix ι ι ℝ) := A*B-B*A

/-- Entries of the double commutator in the phase basis. -/
theorem double (K : Matrix ι ι ℝ) (F G : ι → ℝ) (i j : ι) :
    comm (comm K (diagonal F)) (diagonal G) i j =
      K i j * (F j - F i) * (G j - G i) := by
  simp only [comm, Matrix.sub_apply, mul_diagonal, diagonal_mul]
  ring

theorem graphForm (K w : Matrix ι ι ℝ) (hw : ∀ i j, i ≠ j → K i j = -w i j)
    (F G : ι → ℝ) (i : ι) :
    (-1/2 : ℝ) * ∑ j, comm (comm K (diagonal F)) (diagonal G) i j =
      1/2 * ∑ j, w i j * (F j-F i) * (G j-G i) := by
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [double]
  by_cases hij : i = j
  · simp [hij]
  · rw [hw _ _ hij]; ring

omit [DecidableEq ι] in
/-- Orthogonal partner labels remove the phases, including off-diagonal entries. -/
theorem reduction (p : ι → ℝ) (hp : ∀ l, 0 ≤ p l) (b : ι → ι → ℂ) (u : ι → ℂ)
    (hu : ∀ l, u l * star (u l) = 1) (i j : ι) :
    ∑ l, ((↑(Real.sqrt (p l)) : ℂ) * u l * b i l) *
      star ((↑(Real.sqrt (p l)) : ℂ) * u l * b j l) =
      ∑ l, (p l : ℂ) * b i l * star (b j l) := by
  apply Finset.sum_congr rfl
  intro l _
  have hs : (↑(Real.sqrt (p l)) : ℂ)^2 = p l := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (hp l)]
  simp only [star_mul, Complex.star_def, Complex.conj_ofReal]
  have hh := hu l
  rw [Complex.star_def] at hh
  calc
    _ = (↑(Real.sqrt (p l)) : ℂ)^2 * (u l * (starRingEnd ℂ) (u l)) *
      b i l * (starRingEnd ℂ) (b j l) := by ring
    _ = _ := by rw [hs, hh, mul_one]

/-- The limit of each directed contribution, with its sampling weight. -/
theorem edgeLimit {c f g : ℕ → ℝ} {w a b : ℝ}
    (hw : Tendsto c atTop (𝓝 w)) (hf : Tendsto f atTop (𝓝 a))
    (hg : Tendsto g atTop (𝓝 b)) :
    Tendsto (fun i => c i * f i * g i) atTop (𝓝 (w*a*b)) :=
  (hw.mul hf).mul hg

theorem sixDirections (a b c x y z : ℝ) :
    let d₁ := a+b
    let d₂ := a+c
    let d₃ := b+c
    let inv := fun i j k t : ℝ => (((i+j-k)/2+t)/2, ((i+j-k)/2-t)/2)
    inv d₁ d₂ d₃ x = ((a+x)/2,(a-x)/2) ∧
    inv d₁ d₃ d₂ y = ((b+y)/2,(b-y)/2) ∧
    inv d₂ d₃ d₁ z = ((c+z)/2,(c-z)/2) := by
  simp only [Prod.mk.injEq]; exact ⟨⟨by ring,by ring⟩,⟨by ring,by ring⟩,⟨by ring,by ring⟩⟩

omit [DecidableEq ι] in
/-- The two canonical potentials differ by the exact product differential. -/
theorem phaseForm (b : ℝ) (p θ dp dθ : ι → ℝ) :
    ∑ i, b*p i*dθ i = (∑ i, -b*θ i*dp i) + ∑ i, b*(p i*dθ i + θ i*dp i) := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intros; ring

omit [DecidableEq ι] in
/-- Inner product of two encoded histories in the orthogonal clock basis. -/
theorem history [Nonempty ι] (inner : ι → ℂ) (v : ℂ) (h : ∀ i, inner i = v) :
    (∑ i, inner i) / (Fintype.card ι : ℂ) = v := by
  have hc : (Fintype.card ι : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [h, nsmul_eq_mul, hc]

/-- The off-diagonal coefficient after antisymmetrizing the lapse. -/
theorem probe (w r n m n' m' : ℝ) :
    -m * w*r*(n+n')/2 + n*w*r*(m+m')/2 = w*r/2*(n*m'-m*n') := by ring

end Gravity.Information
