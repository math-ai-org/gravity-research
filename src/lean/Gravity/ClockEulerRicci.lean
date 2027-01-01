module
public import Gravity.ClockEulerConnection

/-! Linearization of the actual Ricci contraction, with no metric
equation or prescribed connection variation. -/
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

def change (f d : Patch → Site) (x : Patch) : Triple :=
  fun k i j => dΓ f d k i j x

def product (C D : Triple) (i j : I) :=
  ∑ k, ∑ l, (C k i j * D l k l - C k i l * D l j k)

def rate (f d : Patch → Site) (x : Patch) (i j : I) :=
  (∑ k, (partialD k (dΓ f d k i j) x - partialD j (dΓ f d k i k) x)) +
    product (change f d x) (Γ (f x)) i j + product (Γ (f x)) (change f d x) i j

include h
theorem gammaLine (d : Patch → Site) (k i j : I) :
    HasDerivAt (fun t : ℝ => Γ (f x + t • d x) k i j) (change f d x k i j) 0 :=
  line ((smoothΓ h k i j).differentiableAt (by simp)) d

include a b
theorem torsion (k i j : I) : change f d x k i j = change f d x k j i := by
  apply (gammaLine h d k i j).unique
  apply (gammaLine h d k j i).congr_of_eventuallyEq
  filter_upwards with t
  exact gammaSym ((a.linear b t).compatible x) k i j

theorem ricciLine (i j : I) :
    HasDerivAt (fun t : ℝ => ricci (f x + t • d x) i j) (rate f d x i j) 0 := by
  have v := gammaLine h d
  have w := variedD a b h
  have l := HasDerivAt.fun_sum (u := Finset.univ) fun k _ =>
    ((w k k i j).fun_sub (w j k i k)).fun_add
      (HasDerivAt.fun_sum (u := Finset.univ) fun m _ =>
        ((v k i j).fun_mul (v m k m)).fun_sub ((v k i m).fun_mul (v m j k)))
  simp only [zero_smul,add_zero,add_sub_add_comm,Finset.sum_add_distrib] at l
  simpa only [rate,product,add_assoc,ricci,Jet.curv,Γ,Finset.sum_add_distrib] using! l

end Gravity.ClockRecursion.Space
