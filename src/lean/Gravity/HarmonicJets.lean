module
public import Gravity.Base

/-! Pointwise calculation in a normal orthonormal frame, signature
(-,+,+,+). At the frame origin the connection vanishes. In particular
the first derivative of curvature is linear in the third metric jet.
These calculations do not construct a normal frame on a manifold. -/
noncomputable section
@[expose] public section
namespace Gravity.HarmonicJets

abbrev Index := Fin 4
abbrev Vec := Index → ℝ
abbrev Two := Index → Index → ℝ
abbrev Three := Index → Index → Index → ℝ
abbrev Four := Index → Index → Index → Index → ℝ
abbrev Five := Index → Index → Index → Index → Index → ℝ

def sign (a : Index) : ℝ := if a = 0 then -1 else 1
def η (a b : Index) : ℝ := if a = b then sign a else 0
def tr (A : Two) := ∑ a, sign a * A a a
def div (A : Three) (b : Index) := ∑ a, sign a * A a a b
def reverse (A : Two) (a b : Index) := A a b - η a b * tr A / 2

def slot (h : Four) (i a b : Index) :=
  (h i b a i + h a i i b - h i i a b - h a b i i) / 2

def ricci (h : Four) (a b : Index) := ∑ i, sign i * slot h i a b
def stress (p : Vec) (a b : Index) := reverse (fun i j => p i*p j) a b
def gauge (D : Two) (a b : Index) := reverse (fun i j => (D i j + D j i)/2) a b

theorem signature (a : Index) : sign a * sign a = 1 := by
  unfold sign
  split <;> norm_num

theorem contraction (v : Vec) (b : Index) : ∑ a, sign a * (η a b * v a) = v b := by
  rw [Finset.sum_eq_single b]
  · rw [η, ite_eq_left rfl, ← mul_assoc, signature, one_mul]
  · intro a _ h; simp [η,h]
  · simp

theorem sumHalf (f : Index → ℝ) : (∑ i, f i) / 2 = ∑ i, f i / 2 := by
  simp only [div_eq_mul_inv, Finset.sum_mul]

theorem divergence (A : Three) (b : Index) :
    div (fun i => reverse (A i)) b = div A b - tr (A b)/2 := by
  simp only [div, reverse, mul_sub, Finset.sum_sub_distrib, ← mul_div_assoc,
    ← sumHalf]
  rw [contraction (fun i => tr (A i)) b]

/-- The last three indices are partial derivatives. The first is
placed first so that h r is a second jet differentiated along r. -/
structure Third (h : Five) : Prop where
  metric : ∀ r i j a b, h r i j a b = h r j i a b
  outer : ∀ r i j a b, h r i j a b = h a i j r b
  inner : ∀ r i j a b, h r i j a b = h r i j b a

theorem exchange {h : Five} (s : Third h) (i j b : Index) :
    slot (h i) j i b + slot (h j) i j b =
      (slot (h b) j i i + slot (h b) i j j)/2 := by
  have last (r a d k l : Index) : h r a d k l = h l a d k r :=
    (s.inner _ _ _ _ _).trans ((s.outer _ _ _ _ _).trans (s.inner _ _ _ _ _))
  unfold slot
  simp only [last i i j j b, last i j j i b, last j j i i b, last j i i j b,
    s.outer i i b j j, s.outer j j b i i]
  simp only [s.inner i j b j i, s.inner j i b i j, s.inner b i j j i,
    s.metric b j i]
  ring

theorem bianchi {h : Five} (s : Third h) (b : Index) :
    div (fun r => reverse (ricci (h r))) b = 0 := by
  rw [divergence]
  unfold div ricci tr
  simp only [Finset.mul_sum]
  let L (i j : Index) := sign i * (sign j * slot (h i) j i b)
  let R (i j : Index) := sign i * (sign j * slot (h b) j i i)
  have e (i j : Index) : L i j + L j i = (R i j + R j i)/2 := by
    unfold L R
    rw [mul_left_comm (sign j) (sign i), mul_left_comm (sign j) (sign i),
      ← mul_add, ← mul_add, ← mul_add, ← mul_add, exchange s]
    ring
  have a := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ =>
    Finset.sum_congr (s₁ := Finset.univ) rfl (fun j _ => e i j))
  simp only [Finset.sum_add_distrib, ← sumHalf] at a
  rw [Finset.sum_comm (f := fun i j => L j i), Finset.sum_comm (f := fun i j => R j i)] at a
  change (∑ i, ∑ j, L i j) - (∑ i, ∑ j, R i j)/2 = 0
  linarith

def productJet (p : Vec) (H : Two) (r a b : Index) := H r a * p b + p a * H r b

theorem stressDivergence (p : Vec) (H : Two) (sym : ∀ a b, H a b = H b a) (b : Index) :
    div (fun r => reverse (productJet p H r)) b = tr H * p b := by
  rw [divergence]
  unfold div tr productJet
  rw [sumHalf, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sym b i]
  ring

def symJet (A : Three) (r a b : Index) := (A r a b + A r b a)/2

theorem gaugeDivergence (A : Three) (b : Index) :
    div (fun r => gauge (A r)) b =
      (div A b + ∑ i, sign i * (A i b i - A b i i))/2 := by
  change div (fun r => reverse (symJet A r)) b = _
  rw [divergence]
  unfold div tr symJet
  rw [sumHalf, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, sumHalf]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- C is the harmonic constraint, D its covariant first derivative and
A its second derivative. The contracted commutator and derivative of
the lower order gauge term are expressed using smooth coefficients. -/
theorem wave {h : Five} (s : Third h) (p C : Vec) (H D : Two) (A : Three)
    (R L : Three) (K : Four) (g : ℝ)
    (sym : ∀ a b, H a b = H b a) (scalar : tr H = 0)
    (commute : ∀ i b, A i b i - A b i i = ∑ j, R i b j * C j)
    (reduced : ∀ i b, reverse (ricci (h i)) i b =
      g^2 * reverse (productJet p H i) i b + gauge (A i) i b +
      ∑ j, (L i b j * C j + ∑ k, K i b j k * D j k))
    (b : Index) :
    div A b = -(∑ i, sign i * ∑ j, R i b j * C j) -
      2 * ∑ i, sign i * ∑ j, (L i b j * C j + ∑ k, K i b j k * D j k) := by
  have e := bianchi s b
  unfold div at e
  simp only [reduced, mul_add, Finset.sum_add_distrib,
    mul_left_comm (sign _) (g^2), ← Finset.mul_sum] at e
  have t := stressDivergence p H sym b
  have a := gaugeDivergence A b
  simp only [commute] at a
  rw [scalar, zero_mul] at t
  unfold div at t a
  rw [t, a] at e
  simp only [div, Finset.sum_add_distrib, mul_add]
  linarith

/-- On an initial slice D has only a normal row. Its four normal
projections are determined by the Hamiltonian and momentum constraints. -/
theorem normalZero (D : Two) (tangent : ∀ i, i ≠ 0 → ∀ j, D i j = 0)
    (projection : ∀ j, gauge D 0 j = 0) : ∀ i j, D i j = 0 := by
  have trace : tr (fun i j => (D i j + D j i)/2) = -D 0 0 := by
    unfold tr
    rw [Finset.sum_eq_single (0 : Index)]
    · simp [sign]
    · intro a _ h; simp [tangent a h]
    · simp
  intro i j
  by_cases hi : i = 0
  · subst i
    have h := projection j
    rw [gauge, reverse, trace] at h
    by_cases hj : j = 0
    · subst j; simp [η, sign] at h; linarith
    · rw [tangent j hj] at h
      simp [η, Ne.symm hj] at h
      linarith
  exact tangent i hi j

end Gravity.HarmonicJets
