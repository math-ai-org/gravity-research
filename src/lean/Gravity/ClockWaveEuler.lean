module
public import Gravity.ClockWaveQuadratic

/-! Hamiltonian derivatives of the quadratic density. The tensor
Euler derivative includes the second derivative of the coefficient
of h'', with the opposite sign from the h' term. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockKinetic.Waves
open Filter Topology Set MeasureTheory
open scoped ContDiff
variable {A Z b c U : ℝ} {Ω : Set X} {f : X → ℝ}
  {h p l k s w : ℝ}

structure Slice where
  h : ℝ → ℝ
  p : ℝ → ℝ
  φ : ℝ → ℝ
  s : ℝ → ℝ
  dh : ContDiff ℝ ∞ h
  dφ : ContDiff ℝ ∞ φ

namespace Slice
variable (v : Slice) (E : Energy) (x : ℝ)

def dH := deriv (fun a => E a (v.p x) (deriv v.h x) (deriv (deriv v.h) x)
    (v.s x) (deriv v.φ x)) (v.h x)
def dP := deriv (fun a => E (v.h x) a (deriv v.h x) (deriv (deriv v.h) x)
    (v.s x) (deriv v.φ x)) (v.p x)
def dL := deriv (fun a => E (v.h x) (v.p x) a (deriv (deriv v.h) x)
    (v.s x) (deriv v.φ x)) (deriv v.h x)
def dK := deriv (fun a => E (v.h x) (v.p x) (deriv v.h x) a
    (v.s x) (deriv v.φ x)) (deriv (deriv v.h) x)
def dS := deriv (fun a => E (v.h x) (v.p x) (deriv v.h x) (deriv (deriv v.h) x)
    a (deriv v.φ x)) (v.s x)
def dW := deriv (fun a => E (v.h x) (v.p x) (deriv v.h x) (deriv (deriv v.h) x)
    (v.s x) a) (deriv v.φ x)

def force := -v.dH E x + deriv (v.dL E) x - deriv (deriv (v.dK E)) x
def source := deriv (v.dW E) x

variable (A Z b c u : ℝ)

theorem squareD (s : ℝ) : deriv (fun a : ℝ => a^2) s = 2*s := by
  simp

theorem tensorSpeed : v.dP (second A Z b c u) x = A / 4 * v.p x := by
  unfold dP second
  simp only [deriv_sub_const,deriv_add_const,deriv_div_const]
  rw [deriv_const_mul _ (by fun_prop),squareD]
  ring

theorem scalarSpeed : v.dS (second A Z b c u) x = Z * v.s x := by
  unfold dS second
  simp only [deriv_sub_const,deriv_const_add,deriv_div_const]
  rw [deriv_const_mul _ (by fun_prop),squareD]
  ring

theorem position : v.dH (second A Z b c u) x =
    -4*b*deriv (deriv v.h) x - 2*u*v.h x := by
  unfold dH second
  rw [deriv_fun_sub (by fun_prop) (by fun_prop),deriv_sub_const,deriv_sub_const,
    deriv_const_sub,deriv_mul_const (by fun_prop),
    deriv_const_mul _ (by fun_prop),deriv_const_mul _ (by fun_prop),squareD]
  simp
  ring

theorem first : v.dL (second A Z b c u) x = -4*b*deriv v.h x := by
  unfold dL second
  simp only [deriv_sub_const]
  rw [deriv_const_sub,deriv_const_mul _ (by fun_prop),squareD]
  ring

theorem highest : v.dK (second A Z b c u) x = -4*b*v.h x := by
  unfold dK second
  simp only [deriv_sub_const]
  rw [deriv_const_sub,deriv_const_mul _ (by fun_prop)]
  simp

theorem gradient : v.dW (second A Z b c u) x = -2*c*deriv v.φ x := by
  unfold dW second
  rw [deriv_sub_const,deriv_const_sub,deriv_const_mul _ (by fun_prop),squareD]
  ring
end Slice

end Gravity.ClockKinetic.Waves
