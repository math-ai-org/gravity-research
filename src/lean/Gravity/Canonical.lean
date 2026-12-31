module

public import Gravity.Base

noncomputable section

@[expose] public section

namespace Gravity.Canonical

/-- Test a bilinear residual on every covector pair, then on basis vectors. -/
theorem probeSeparation {n : ℕ} (Q : Fin n → Fin n → ℝ)
    (h : ∀ u v : Fin n → ℝ, ∑ i, ∑ j, Q i j * u i * v j = 0) :
    ∀ i j, Q i j = 0 := by
  intro i j
  simpa [mul_ite] using h (fun k => if k = i then 1 else 0)
    (fun k => if k = j then 1 else 0)

/-- The derivatives of the two lapse weights cancel after symmetrization. -/
theorem shift (n m ni mi nj mj nij mij : ℝ) :
    (ni*mj+n*mij-mi*nj-m*nij)+(nj*mi+n*mij-mj*ni-m*nij) =
    2*(n*mij-m*nij) := by ring

/-- Contract the two curvature variations with the momentum gradient.
Here vH is the contraction with the Hessian, trH its metric trace. -/
theorem antisym (b r n m vHn vHm trHn trHm trV localTerm : ℝ) :
    r*(m*n*localTerm + b*n*(vHm-trV*trHm)) -
    r*(n*m*localTerm + b*m*(vHn-trV*trHn)) =
    r*b*((n*vHm-m*vHn)-trV*(n*trHm-m*trHn)) := by ring

/-- In an orthonormal frame contract the kinetic Hessian along P with q and P.
The two resulting responses are -2 B tr(v) and B (P:v - tr(P) tr(v)).
No polynomial ansatz. The origin has undergone the stated canonical shift. -/
theorem kinetic (B P normSq : ℝ) (hB : B ≠ 0) (v w f : ℝ → ℝ)
    (trace : ∀ t, HasDerivAt (fun x => -2*B*v x) (2*P) t)
    (along : ∀ t, HasDerivAt (fun x => B*(w x-P*v x)) (2*normSq) t)
    (grad : ∀ t, HasDerivAt f (w t) t) (v0 : v 0 = 0) (w0 : w 0 = 0) :
    ∀ t, f t = f 0 + t^2/B*(normSq-P^2/2) := by
  have lin (g : ℝ → ℝ) (c : ℝ) (hg : ∀ t, HasDerivAt g c t)
      (h : g 0 = 0) : ∀ t, g t = t*c := by
    have e := primitive (g := fun t => t*c) hg
      (fun t => by simpa using (hasDerivAt_id' t).mul_const c) (by simp [h])
    exact fun t => congrFun e t
  have a := lin _ _ trace (by simp [v0])
  have b := lin _ _ along (by simp [v0,w0])
  have hw (t : ℝ) : w t = 2*t/B*(normSq-P^2/2) := by
    field_simp
    have ht := a t
    have hu := b t
    linear_combination hu - (P/2)*ht
  have eq := primitive (g := fun x => f 0 + x^2/B*(normSq-P^2/2)) grad
    (fun t => by
      rw [hw]
      convert (((hasDerivAt_id' t).pow 2).div_const B |>.mul_const (normSq-P^2/2)
        |>.const_add (f 0)) using 1
      simp) (by simp)
  exact fun t => congrFun eq t

/-- Legendre transform, including trace reversal and Λ.
K2 and k are the squared norm and trace of extrinsic curvature. -/
theorem legendre (B N r K2 k R Λ : ℝ) (h : B ≠ 0) :
    let P2 := B^2*(K2-2*k^2+3*k^2)
    let P := B*(k-3*k)
    2*N*r*B*(K2-k^2)-N*r*((P2-P^2/2)/B-B*R+2*B*Λ) =
      B*N*r*(R+K2-k^2-2*Λ) := by
  dsimp
  field_simp
  ring

/-- Scalar-field bracket after integration by parts, one contracted index. -/
theorem matterBracket (n m dn dm p q dφ localTerm : ℝ) :
    m*p*(-dn*q*dφ+n*localTerm)-n*p*(-dm*q*dφ+m*localTerm) =
    p*dφ*(q*(n*dm-m*dn)) := by ring

/-- The inverse metric cancels the shift in the mass shell. -/
theorem cone (N r ξ w k : ℝ) (hn : N ≠ 0) (hr : r ≠ 0) :
    -w^2/N^2 + 2*ξ*w*k/N^2 + (1/r^2-ξ^2/N^2)*k^2 =
      -(w-ξ*k)^2/N^2 + k^2/r^2 := by field_simp; ring

/-- The local variational identity for independent test components. -/
theorem fieldEquation (R g T : Fin 4 → Fin 4 → ℝ) (s Λ B κ : ℝ)
    (unit : 2*B*κ = 1)
    (stat : ∀ u v : Fin 4 → ℝ, ∑ i, ∑ j,
      (B*(R i j-s/2*g i j+Λ*g i j)-T i j/2)*u i*v j = 0) :
    ∀ i j, R i j-s/2*g i j+Λ*g i j = κ*T i j := by
  intro i j
  have e := probeSeparation (fun i j => B*(R i j-s/2*g i j+Λ*g i j)-T i j/2) stat i j
  linear_combination 2*κ*e - (R i j-s/2*g i j+Λ*g i j)*unit

/-- The exact nonlinear, flat-slice scalar constraint. -/
theorem shear (u v b : ℝ) (hb : b ≠ 0) :
    let a := (u^2+v^2-b^2)/(2*b)
    (a+2*b)^2 = a^2+(b+u)^2+(b-u)^2+2*v^2 := by
  dsimp; field_simp; ring

/-- A trace-only and a momentum-carrying preparation fix both coefficients. -/
theorem onShell (a b B R J S : ℝ) (hB : B ≠ 0) (hr : R ≠ 0) (hj : J ≠ 0)
    (first : 2*B*(a+2*b)*R = 0)
    (second : (1-a*B)*J + 2*B*(a+2*b)*S = 0) :
    a = 1/B ∧ b = -1/(2*B) := by
  have h : a+2*b = 0 := by
    rcases mul_eq_zero.mp ((mul_eq_zero.mp first).resolve_right hr) with h|h
    · exact False.elim ((mul_ne_zero (by norm_num) hB) h)
    · exact h
  rw [h, mul_zero, zero_mul, add_zero] at second
  have ha := (mul_eq_zero.mp second).resolve_right hj
  constructor
  · field_simp; linarith
  · field_simp; linear_combination B*h + ha

/-- The only differentiated row of the trace-reversed shear is constant,
with no differentiability requirement on u,v for this cancellation. -/
theorem shearDivergence (u v : ℝ → ℝ) (b x : ℝ) :
    let a := fun y => (u y^2+v y^2-b^2)/(2*b)
    let k := fun y => a y+(b+u y)+(b-u y)
    HasDerivAt (fun y => a y - k y) 0 x ∧
      HasDerivAt (fun _ : ℝ => (0:ℝ)) 0 x ∧ HasDerivAt (fun _ : ℝ => (0:ℝ)) 0 x := by
  dsimp
  refine ⟨?_,hasDerivAt_const _ _,hasDerivAt_const _ _⟩
  convert hasDerivAt_const x (-2*b) using 1
  funext
  ring

end Gravity.Canonical
