module
public import Gravity.HarmonicJets
public import Gravity.ScalarVariation

/-! Jacobi and Palatini variations in a normal orthonormal frame.
The varied connection is allowed to be nonzero at the frame origin.
Only the unperturbed connection vanishes there. -/
noncomputable section
@[expose] public section
namespace Gravity.NormalVariation
open HarmonicJets

abbrev Mat := Matrix Index Index ℝ

theorem jacobi (A : Mat) :
    HasDerivAt (fun s : ℝ => ((1 : Mat) + s • A).det) (∑ i, A i i) 0 := by
  let term := fun (p : Equiv.Perm Index) (i : Index) (s : ℝ) => (1 : Mat) (p i) i + s * A (p i) i
  let first := fun (p : Equiv.Perm Index) =>
    ∑ i, (∏ j ∈ Finset.univ.erase i, term p j 0) • A (p i) i
  have h (p : Equiv.Perm Index) :
      HasDerivAt (fun s => ∏ i, term p i s) (first p) 0 := by
    apply HasDerivAt.fun_finsetProd
    intro i _
    simpa [term] using! (((hasDerivAt_id' (0:ℝ)).mul_const (A (p i) i)).const_add ((1 : Mat) (p i) i))
  have zero (p : Equiv.Perm Index) (ne : p ≠ 1) : first p = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    obtain ⟨j, neq, move⟩ : ∃ j, j ≠ i ∧ p j ≠ j := by
      by_contra! fixed
      apply ne
      apply Equiv.ext
      intro j
      change p j = j
      by_cases ji : j = i
      · subst j
        by_contra hn
        exact hn (p.injective (fixed (p i) hn))
      exact fixed j ji
    rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨neq,Finset.mem_univ _⟩)
      (by simp [term, Matrix.one_apply,move]), zero_smul]
  let sgn := fun p : Equiv.Perm Index => ((Equiv.Perm.sign p : ℤ) : ℝ)
  have d : HasDerivAt (fun s : ℝ => ((1 : Mat) + s • A).det)
      (∑ p, sgn p * first p) 0 := by
    simp only [Matrix.det_apply']
    exact HasDerivAt.fun_sum fun p _ => (h p).const_mul (sgn p)
  rw [Finset.sum_eq_single 1 (fun p _ hp => by rw [zero p hp,mul_zero]) (by simp)] at d
  simpa [sgn,first,term,Matrix.one_apply] using d

def unit (i j : Index) (a b : Index) : ℝ := if a = i ∧ b = j then 1 else 0
def dyad (i j : Index) (φ : ℝ) : Two :=
  fun a b => φ * (unit i j a b + unit j i a b) / 2

theorem traceDyad (i j : Index) (φ : ℝ) : tr (dyad i j φ) = φ * η i j := by
  rw [tr,Finset.sum_eq_single i]
  · by_cases h : i = j
    · subst j; simp [dyad,unit,η]; ring
    · simp [dyad,unit,η,h]
  · intro a _ h
    simp [dyad,unit,h]
  · simp

def change (i j : Index) (φ : ℝ) : Mat := Matrix.of fun a b => sign a * dyad i j φ a b

/-- d is the absolute inverse determinant in the coordinates of the
integration measure. The matrix in parentheses is the relative change. -/
def determinant (d : ℝ) (i j : Index) (φ s : ℝ) :=
  d * ((1 : Mat) + s • change i j φ).det

theorem detBase (d : ℝ) (i j : Index) (φ : ℝ) : determinant d i j φ 0 = d := by
  simp [determinant]

theorem detDerivative (d : ℝ) (i j : Index) (φ : ℝ) :
    HasDerivAt (determinant d i j φ) (d * (φ * η i j)) 0 := by
  rw [← traceDyad]
  exact (jacobi (change i j φ)).const_mul d


structure Second (h : Four) : Prop where
  metric : ∀ a b r s, h a b r s = h b a r s
  partials : ∀ a b r s, h a b r s = h a b s r

def connectionJet (h : Four) (r a b c : Index) :=
  sign a * (h a c r b + h a b r c - h b c r a) / 2

def linearRic (D : Four) (a b : Index) :=
  ∑ k, (D k k a b - D b k a k)

theorem contracted {h : Four} (sym : Second h) (a b : Index) :
    linearRic (connectionJet h) a b = ricci h a b := by
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold connectionJet slot
  rw [sym.metric k a, sym.partials k b k a, sym.partials k k b a, sym.metric k a]
  ring

theorem symmetric {h : Four} (sym : Second h) (a b : Index) :
    ricci h a b = ricci h b a := by
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold slot
  rw [sym.metric b a, sym.metric k b, sym.metric k a, sym.partials k k b a,
    sym.partials b k a k, sym.partials a k b k]
  ring

def curvature (Γ : Three) (D : Four) (a b : Index) :=
  linearRic D a b + ∑ k, ∑ l, (Γ k l k * Γ l a b - Γ k l b * Γ l a k)

/-- Γ and ∂Γ in one fixed coordinate frame along the metric variation.
The derivative of ∂Γ is input separately, before contraction. -/
structure Curve (h : Four) where
  sym : Second h
  Γ : ℝ → Three
  D : ℝ → Four
  dΓ : Three
  dD : Four
  normal : Γ 0 = 0
  base : D 0 = connectionJet h
  vary : ∀ a b c, HasDerivAt (fun s => Γ s a b c) (dΓ a b c) 0
  mixed : ∀ r a b c, HasDerivAt (fun s => D s r a b c) (dD r a b c) 0

variable {h : Four} (C : Curve h)

theorem ricciBase (a b : Index) : curvature (C.Γ 0) (C.D 0) a b = ricci h a b := by
  simp [curvature,C.normal,C.base,contracted C.sym]

theorem palatini (a b : Index) :
    HasDerivAt (fun s => curvature (C.Γ s) (C.D s) a b) (linearRic C.dD a b) 0 := by
  have l : HasDerivAt (fun s => linearRic (C.D s) a b) (linearRic C.dD a b) 0 :=
    HasDerivAt.fun_sum fun k _ => (C.mixed k k a b).fun_sub (C.mixed b k a k)
  have q (i j k m n p : Index) :
      HasDerivAt (fun s => C.Γ s i j k * C.Γ s m n p) 0 0 := by
    simpa [C.normal] using (C.vary i j k).fun_mul (C.vary m n p)
  have u (k l : Index) :
      HasDerivAt (fun s => C.Γ s k l k * C.Γ s l a b - C.Γ s k l b * C.Γ s l a k) 0 0 := by
    simpa using (q k l k l a b).fun_sub (q k l b l a k)
  have v := HasDerivAt.fun_sum (u := Finset.univ) (fun k _ =>
    HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => u k j))
  simpa [curvature] using l.fun_add v

def scalar (i j : Index) (φ s : ℝ) := ∑ a, ∑ b,
  (η a b + s * dyad i j φ a b) * curvature (C.Γ s) (C.D s) a b

theorem scalarBase (i j : Index) (φ : ℝ) : scalar C i j φ 0 = tr (ricci h) := by
  simp [scalar,ricciBase,η,ite_mul,tr]

theorem pair (sym : Second h) (i j : Index) (φ : ℝ) :
    (∑ a, ∑ b, dyad i j φ a b * ricci h a b) = φ * ricci h i j := by
  simp only [dyad, mul_add, add_div, add_mul, Finset.sum_add_distrib]
  simp [unit, ite_and, ite_mul, mul_ite, ite_div]
  rw [symmetric sym j i]
  ring

theorem derivative (i j : Index) (φ : ℝ) :
    HasDerivAt (scalar C i j φ) (φ * ricci h i j + tr (linearRic C.dD)) 0 := by
  have step (a b : Index) : HasDerivAt
      (fun s => (η a b + s * dyad i j φ a b) * curvature (C.Γ s) (C.D s) a b)
      (dyad i j φ a b * ricci h a b + η a b * linearRic C.dD a b) 0 := by
    have l := ((hasDerivAt_id' (0:ℝ)).mul_const (dyad i j φ a b)).const_add (η a b)
    simpa [ricciBase] using l.fun_mul (palatini C a b)
  have d := HasDerivAt.fun_sum (u := Finset.univ) (fun a _ =>
    HasDerivAt.fun_sum (u := Finset.univ) (fun b _ => step a b))
  simp only [Finset.sum_add_distrib,pair C.sym] at d
  unfold scalar
  simpa [η,ite_mul,tr] using d

end Gravity.NormalVariation
