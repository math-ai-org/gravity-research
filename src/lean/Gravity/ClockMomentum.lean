module
public import Gravity.ClockConformal

/-! Solve the momentum equation by a trace-free longitudinal correction.
A transverse trace-free term is then free to solve the energy equation. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockKinetic
open MeasureTheory Filter Topology Set
open scoped ContDiff
namespace Plane

def longitudinal (w : I → ℝ) (l : X) := l 6 = 0 ∧ trP l = 0 ∧ ∀ i, contract w l i = w i
def transverse (w : I → ℝ) (h : X) := h 6 = 0 ∧ trP h = 0 ∧ ∀ i, contract w h i = 0
def compatible (w : I → ℝ) (x S : X) (g : ℝ) :=
  ∀ i, contract w S i = x 6 * g / 2 * w i

theorem contractAdd (w : I → ℝ) (x l : X) (r : ℝ) (i : I) :
    contract w (x+r • l) i = contract w x i + r * contract w l i := by
  simp only [contract,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,Finset.sum_add_distrib,
    Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring

def correction (x S : X) (g A B C D t : ℝ) :=
  (A*trP x + (x 6*B+S 6*g)/2)*t^2/2 +
  (A*trP S + C*trP x/2 + (x 6*D/2+S 6*B)/2)*t^3/3 +
  (C*trP S/2 + S 6*D/4)*t^4/4

def base (x S l : X) (g A B C D t : ℝ) := x + t • S + correction x S g A B C D t • l

theorem baseA (x S l : X) (g A B C D t : ℝ) : AnalyticAt ℝ (base x S l g A B C D) t := by
  unfold base correction
  fun_prop

theorem corrected (x S : X) (g A B C D t : ℝ) :
    HasDerivAt (correction x S g A B C D)
      (deriv (cubic 0 A C) t * (trP x+t*trP S) +
      (x 6+t*S 6) * deriv (cubic g B D) t/2 - x 6*g/2) t := by
  have d := hasDerivAt_id' t
  have m (a : ℝ) (n : ℕ) := (((d.fun_pow n).const_mul a).div_const (n:ℝ))
  convert! ((m (A*trP x + (x 6*B+S 6*g)/2) 2).add
    (m (A*trP S + C*trP x/2 + (x 6*D/2+S 6*B)/2) 3)).add
    (m (C*trP S/2 + S 6*D/4) 4) using 1
  norm_num [cubicD]
  ring

theorem basePoint (x S l : X) (g A B C D : ℝ) :
    base x S l g A B C D 0 = x ∧ HasDerivAt (base x S l g A B C D) S 0 := by
  refine ⟨by simp [base,correction],?_⟩
  simpa [cubicD] using! (((hasDerivAt_id' (0:ℝ)).smul_const S).const_add x).fun_add
    ((corrected x S g A B C D 0).smul_const l)

theorem momentum {x S l h : X} {w : I → ℝ} {g : ℝ} {y : ℝ → ℝ} {t : ℝ}
    (hl : longitudinal w l) (hh : transverse w h) (hs : compatible w x S g)
    (A B C D : ℝ) (dy : DifferentiableAt ℝ y t) (i : I) :
    let Y := fun r => base x S l g A B C D r + y r • h
    contract w (deriv Y t) i = (deriv (cubic 0 A C) t * trP (Y t) +
      Y t 6 * deriv (cubic g B D) t / 2) * w i := by
  intro Y
  have d := ((((hasDerivAt_id' t).smul_const S).const_add x).fun_add
    ((corrected x S g A B C D t).smul_const l)).fun_add (dy.hasDerivAt.smul_const h)
  have tr (u v : X) (r : ℝ) : trP (u+r • v) = trP u + r * trP v := by simp [trP]; ring
  have m : trP (Y t) = trP x + t * trP S := by simp [Y,base,tr,hl.2.1,hh.2.1]
  have n : Y t 6 = x 6 + t * S 6 := by simp [Y,base,hl.1,hh.1]
  rw [m,n,show deriv Y t = _ from d.deriv,one_smul,contractAdd,contractAdd,hs,hl.2.2,hh.2.2]
  ring

end Plane
end Gravity.ClockKinetic
