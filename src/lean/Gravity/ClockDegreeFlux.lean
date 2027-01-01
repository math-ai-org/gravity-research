module
public import Gravity.ClockDegreeShift

/-! Recast the tested momentum derivative as a weak divergence,
retaining the connection contribution to the tensor density. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockRecursion
open ClockKinetic Filter Topology Set MeasureTheory
open scoped ContDiff
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
open Jet (Triple)
variable {N M : Patch → ℝ}
namespace Geometry
variable (g : Geometry) (L : B × X → ℝ) (z : B) (v : X)

def tensor (i j : I) :=
  fderiv ℝ L (z,v) (0,axis (slot i j)) / (if i = j then 1 else 2)

def matter := fderiv ℝ L (z,v) (0,axis 6)

def lower (x : Patch) (k : I) :=
  (∑ i, ∑ j, g.Γ x k i j * tensor L z v i j) - g.u x k * matter L z v

theorem tensorSym (i j : I) : tensor L z v i j = tensor L z v j i := by
  simp only [tensor,swap i j,eq_comm (a := i) (b := j)]

theorem onMatrix (C : Matrix3) (s : ℝ) :
    fderiv ℝ L (z,v) (0,encode C s) =
      (∑ i, ∑ j, tensor L z v i j * C i j) + matter L z v * s := by
  let D := (fderiv ℝ L (z,v)).comp (ContinuousLinearMap.inr ℝ B X)
  change D (encode C s) = _
  rw [pairing]
  have a (i) : coordinates D i = fderiv ℝ L (z,v) (0,axis i) := rfl
  norm_num [a,tensor,slot,encode,matter,Fin.sum_univ_three,Fin.sum_univ_succ]
  ring

theorem onShift (x : Patch) :
    fderiv ℝ L (z,v) (0,g.shift N M x) =
      ∑ i, ((∑ j, tensor L z v i j * partialD j (Y N M i) x) -
        g.lower L z v x i * Y N M i x) := by
  rw [shift,onMatrix]
  have t : (∑ i, ∑ j, tensor L z v i j * ∑ k, g.Γ x k i j * Y N M k x) =
      ∑ k, (∑ i, ∑ j, g.Γ x k i j * tensor L z v i j) * Y N M k x := by
    simp only [Finset.mul_sum,Finset.sum_mul]
    conv_lhs => arg 2; ext; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring
  simp only [cov,lower,sub_mul,mul_sub,Finset.sum_sub_distrib]
  rw [t,sub_sub_eq_add_sub]
  have eq : matter L z v * (∑ i, g.u x i * Y N M i x) =
      ∑ i, g.u x i * matter L z v * Y N M i x := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [eq]
  ring

def flux (b : Patch → B) (w : Patch → X) (i j : I) (x : Patch) :=
  tensor L (b x) (w x) i j

def drift (b : Patch → B) (w : Patch → X) (i : I) (x : Patch) :=
  g.lower L (b x) (w x) x i

theorem weakShift {O : Set Patch} {b : Patch → B} {w : Patch → X}
    (n : test O N) (m : test O M)
    (a : ∀ i j, ContDiff ℝ 1 (flux L b w i j)) (d : ∀ i, Continuous (g.drift L b w i)) :
    testShift L b w (g.shift N M) = bracket (flux L b w) (g.drift L b w) N M := by
  have sym (x i j) : flux L b w i j x = flux L b w j i x := tensorSym _ _ _ i j
  rw [← rateIntegral 0 n m sym (fun _ _ i j => (a i j).continuous.continuousAt)
    (fun _ _ i => (d i).continuousAt)]
  apply integral_congr_ae
  filter_upwards with x
  rw [rateFormula 0 n m x (sym x)]
  exact g.onShift _ _ _ _

end Geometry
end Gravity.ClockRecursion
