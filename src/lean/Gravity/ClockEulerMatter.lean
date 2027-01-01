module
public import Gravity.ClockEulerDeWitt

/-! Variation of the scalar energy at fixed pφ, including the
derivative of the physical volume in its denominator. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockRecursion.Space
open ClockKinetic Filter Topology Set MeasureTheory
open scoped ContDiff Matrix Matrix.Norms.Operator
open Potential
open Jet (smooth Triple Quad)
open Gravity.ClockRecursion.Potential.Normal (Γ ricci compatible gammaSym)
variable {f d : Patch → Site} {x : Patch} {p : Site}
variable (a : Honest f) (b : Honest d) (h : (metric (f x).1).PosDef)

open Gravity.ClockRecursion.Potential.Normal (outer Hess)
def speed (u P : X) := P 6 / volumeAt u
def scalar (p : Site) := tr (upper p.1) (outer p.2.1.2)
def scalarEnergy (U : ℝ) (p : Site) (P : X) :=
  (P 6)^2 / (2 * volumeAt p.1) + volumeAt p.1 / 2 * scalar p + volumeAt p.1 * U

def sourceRate (U : ℝ) (p : Site) (P w : X) :=
  (shape p.1 w).trace * (scalar p / 2 + U - (speed p.1 P)^2/2) -
    tr (raised (upper p.1) (tensor w)) (outer p.2.1.2)

def cross (p e : Site) :=
  ∑ i, ∑ j, upper p.1 i j * p.2.1.2 i * e.2.1.2 j

theorem gradientLine (pos : (metric p.1).PosDef) (e : Site) :
    HasDerivAt (fun t : ℝ => scalar (p+t • e))
      (-2 * tr (raised (upper p.1) (tensor e.1)) (outer p.2.1.2) + 2 * cross p e) 0 := by
  have s (i : I) : HasDerivAt (fun t : ℝ => (p+t • e).2.1.2 i) (e.2.1.2 i) 0 := by
    simpa using! ((hasDerivAt_id' (0:ℝ)).mul_const (e.2.1.2 i)).const_add (p.2.1.2 i)
  have r := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
      (upperLine pos e.1 i j).fun_mul ((s i).fun_mul (s j))
  simp only [zero_smul,add_zero,Finset.sum_add_distrib,mul_add,mul_assoc,← Finset.mul_sum] at r
  have z : (∑ i, ∑ j, upper p.1 i j * (e.2.1.2 i * p.2.1.2 j)) =
      ∑ i, ∑ j, upper p.1 i j * (p.2.1.2 i * e.2.1.2 j) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [upperSym _ j i,mul_comm (e.2.1.2 j)]
  rw [z,← two_mul] at r
  simpa only [scalar,tr,cross,outer,mul_assoc] using! r

theorem matterLine (pos : (metric p.1).PosDef) (e : Site) (P : X) (U : ℝ) :
    HasDerivAt (fun t : ℝ => scalarEnergy U (p+t • e) P)
      (volumeAt p.1 * (sourceRate U p P e.1 + cross p e)) 0 := by
  have v := volumeLine pos e.1
  have k := (hasDerivAt_const (x := (0:ℝ)) (c := (P 6)^2)).div (v.const_mul 2)
    (by simpa using (volPos pos).ne')
  have s := (k.fun_add ((v.div_const 2).fun_mul (gradientLine pos e))).fun_add (v.mul_const U)
  simp only [zero_smul,add_zero] at s
  convert s using 1
  · rfl
  unfold sourceRate speed
  have r := (volPos pos).ne'
  field_simp
  ring

end Gravity.ClockRecursion.Space
