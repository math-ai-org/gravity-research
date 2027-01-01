module
public import Gravity.ClockEulerCompatible

/-! The two connection products cancel the derivative of the
densitized inverse metric in the Palatini divergence. -/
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

variable {M : Matrix3} {C L : Triple}

theorem contracted (c : ∀ k, sym (C k)) (M : Matrix3) (i : I) :
    ∑ j, drift M C j i j = -(∑ j, ∑ k, M j k * C i j k) := by
  have t : (∑ j, ∑ k, C j j k * M i k) = ∑ j, ∑ k, C k j k * M i j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by rw [c k k j]
  have u : (∑ j, ∑ k, C i j k * M k j) = ∑ j, ∑ k, M j k * C i j k := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by rw [c i k j,mul_comm]
  simp only [drift,Finset.sum_sub_distrib,t,u]
  ring

theorem legOne (c : ∀ k, sym (C k)) (d : ∀ k, sym (L k)) (M : Matrix3) :
    (∑ i, ∑ j, ∑ k, ∑ l, C i k l * M l j * L k i j) =
      ∑ i, ∑ j, ∑ k, ∑ l, M i j * (C k i l * L l j k) := by
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm (f := fun i k => ∑ l, C i k l * M l j * L k i j)]
  conv_lhs => enter [2,k]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by
    rw [c k l i,d l k j];ring

theorem legTwo (c : ∀ k, sym (C k)) (M : Matrix3) (L : Triple) :
    (∑ i, ∑ j, ∑ k, ∑ l, C j k l * M i l * L k i j) =
      ∑ i, ∑ j, ∑ k, ∑ l, M i j * (L k i l * C l j k) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  conv_lhs => enter [2,k]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
    Finset.sum_congr rfl fun l _ => by rw [c l k j]; ring

theorem link (c : ∀ k, sym (C k)) (d : ∀ k, sym (L k)) (M : Matrix3) :
    (∑ i, ∑ j, ∑ k, (drift M C k i j * L k i j - drift M C j i j * L k i k)) =
      ∑ i, ∑ j, M i j * (product L C i j + product C L i j) := by
  have e : (∑ i, ∑ j, ∑ k, drift M C j i j * L k i k) =
      -(∑ i, ∑ j, ∑ k, ∑ l, M i j * (C k i j * L l k l)) := by
    simp only [← Finset.mul_sum,← Finset.sum_mul,contracted c,neg_mul,Finset.sum_neg_distrib]
    simp only [Finset.sum_mul,Finset.mul_sum]
    conv_lhs => enter [1,2,k]; rw [Finset.sum_comm]; enter [2,i]; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine congrArg Neg.neg (Finset.sum_congr rfl fun i _ => ?_)
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
      Finset.sum_congr rfl fun l _ => by ring
  simp only [Finset.sum_sub_distrib,e]
  simp only [drift,Finset.sum_mul,sub_mul,Finset.sum_sub_distrib,legOne c d,legTwo c,
    product,Finset.mul_sum,mul_sub,mul_add,Finset.sum_add_distrib]
  have l : (∑ i, ∑ j, ∑ k, ∑ l, C l k l * M i j * L k i j) =
      ∑ i, ∑ j, ∑ k, ∑ l, M i j * (L k i j * C l k l) :=
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [l]
  ring

end Gravity.ClockRecursion.Space
