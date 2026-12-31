module
public import Gravity.Base

/-! Appendix G. Two boosts of the same scalar pair determine the
speed and trace coefficient in the trial canonical class. -/
noncomputable section
@[expose] public section
namespace Gravity.CanonicalExchange

/-- Instantaneous energy multiplied by Q². The transverse current can be
rotated onto one axis. The two real quadratures add independently. -/
def reduced (A D B r u x z : ℝ) : ℝ :=
  -(r^2 + 2*r*u)/(8*B) + A*x^2/2 + (A+D)*z^2/4

/-- The scalar transverse metric is s times the plane projector.
The longitudinal momenta are in the quadrature shifted by i. -/
theorem eliminate (A D B Q r u x z : ℝ) (hb : B ≠ 0) (hq : Q ≠ 0) :
    let s := r/(2*B*Q^2)
    let l := x/(2*Q)
    let k := z/(2*Q)
    Q^2 * (A*(2*l^2+k^2) + D*k^2 + B*Q^2/4*(2*s^2-(2*s)^2) - s*u/2)
      = reduced A D B r u x z := by
  dsimp [reduced]
  field_simp
  ring

/-- At the selected coefficients the tensor pair preserves the canonical
one-form and has the measured oscillator energy and stress coupling. -/
theorem tensorPair (g Q X W dX t : ℝ) (hg : g ≠ 0) :
    let h := 2*g*X
    let p := W/(2*g)
    p*(2*g*dX) = W*dX ∧
    2*g^2*p^2 + Q^2/(8*g^2)*h^2 - h*t/2 = (W^2+Q^2*X^2)/2 - g*X*t := by
  dsimp
  constructor <;> field_simp
  ring

namespace ScalarPair

/-- A scalar wave in the xz plane. Coordinates are contravariant. -/
structure Wave where
  t : ℝ
  x : ℝ
  z : ℝ

def alongX (p : Wave) : Wave := ⟨(5*p.t+4*p.x)/3, (4*p.t+5*p.x)/3, p.z⟩
def alongZ (p : Wave) : Wave := ⟨(5*p.t+4*p.z)/3, p.x, (4*p.t+5*p.z)/3⟩
def mass (p : Wave) : ℝ := p.t^2-p.x^2-p.z^2
def left : Wave := ⟨9,0,9⟩
def right : Wave := ⟨9,0,-9⟩

theorem nullPair : mass left = 0 ∧ mass right = 0 ∧
    (∀ p, mass (alongX p) = mass p) ∧ (∀ p, mass (alongZ p) = mass p) := by
  refine ⟨by norm_num [mass,left], by norm_num [mass,right], ?_, ?_⟩ <;>
    intro p <;> simp only [mass,alongX,alongZ] <;> ring

/-- Difference phase of two scalar waves with the same x component.
The scalar stress is polarized before TT projection. The denominator
uses the trial tensor speed. -/
def exchange (A D B : ℝ) (p r : Wave) : ℝ :=
  let Q := p.z-r.z
  let dot := -p.t*r.t+p.x*r.x+p.z*r.z
  let R := 2*p.t*r.t+dot
  let u := 2*p.x*r.x-2*dot
  let j := p.t*r.z+r.t*p.z
  let x := p.t*r.x+r.t*p.x
  2*(p.x*r.x)^2/(4*(B*Q^2-(p.t-r.t)^2/A))-reduced A D B R u x j/Q^2

theorem transverse (A D B : ℝ) (hb : 0 < B) :
    exchange A D B (alongX left) (alongX right) - exchange A D B left right =
      200*(1/B-A) := by
  norm_num [exchange, reduced, alongX, left, right]
  field_simp
  ring

theorem longitudinal (A D B : ℝ) (ha : 0 < A) (speed : A*B = 1) :
    exchange A D B (alongZ (alongX left)) (alongZ (alongX right)) -
      exchange A D B (alongX left) (alongX right) = -512/9*(A+2*D) := by
  have h : B = 1/A := (eq_div_iff ha.ne').mpr (by linarith)
  rw [h]
  norm_num [exchange, reduced, alongX, alongZ, left, right]
  field_simp
  ring

/-- The two comparisons are on the same scalar beat. -/
def comparisons (A D B : ℝ) : Prop :=
  exchange A D B (alongX left) (alongX right) = exchange A D B left right ∧
  exchange A D B (alongZ (alongX left)) (alongZ (alongX right)) =
    exchange A D B (alongX left) (alongX right)

theorem recover (A D B : ℝ) (ha : 0 < A) (hb : 0 < B)
    (boost : comparisons A D B) : A*B = 1 ∧ D = -A/2 := by
  have x := transverse A D B hb
  rw [boost.1, sub_self] at x
  have speed : A*B = 1 := (eq_div_iff hb.ne').mp (by linarith : A = 1/B)
  have z := longitudinal A D B ha speed
  rw [boost.2, sub_self] at z
  exact ⟨speed, by linarith⟩

/-- U = P:S and V = tr(P) tr(S) are independent contractions. -/
theorem displacement (A D B U V : ℝ) (ha : 0 < A) (hb : 0 < B)
    (boost : comparisons A D B) :
    B*(2*A*U - 2*(A+2*D)*V) = 2*U := by
  obtain ⟨speed, hd⟩ := recover A D B ha hb boost
  rw [hd]
  linear_combination 2*U*speed

/-- One real quadrature of a conserved source, with Q scaled to one.
The longitudinal components are fixed by the frequency ratio z.
The TT norm is t, the transverse trace u and transverse current norm x.
Multiplication by 1-z² clears the radiative denominator. -/
theorem invariant (A D B g u t x z : ℝ) (unit : A = 2*g^2)
    (ha : 0 < A) (hb : 0 < B) (boost : comparisons A D B) (s : ℝ) :
    let j := z*s
    let L := z*j
    let stressSq := t^2 + u^2/2 + 2*(z*x)^2 + L^2
    g^2*t^2/2 - (1-z^2)*reduced A D B s u x j =
      g^2/2 * (s^2 - 2*(x^2+j^2) + stressSq - (-s+u+L)^2/2) := by
  obtain ⟨speed, hd⟩ := recover A D B ha hb boost
  have scale : 2*B*g^2 = 1 := by rw [unit] at speed; linarith
  have hB := hb.ne'
  have div (v : ℝ) : v / (8*B) = v*g^2/4 := by
    apply (div_eq_iff (mul_ne_zero (by norm_num) hB)).mpr
    linear_combination -v*scale
  dsimp [reduced]
  rw [div,hd,unit]
  ring

end ScalarPair

end Gravity.CanonicalExchange
