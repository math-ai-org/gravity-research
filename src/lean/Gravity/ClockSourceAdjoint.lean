module
public import Gravity.ClockSourceMode
public import Gravity.ClockTangentWeights

/-! Two integrations by parts in the graph coordinates. The first
removes derivatives of the jet and the second forms the conjugate
momentum equation. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockSource
open TorusModes TorusParseval TorusFrame TorusContinuous UnitAddTorus
open ClockProbe (probe)
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff ComplexConjugate
variable {s n : ℕ} {T : Slab} {t : ℝ}
open TorusGradient (gradient)
open TorusGraph (Slot lift)
open TorusTail (smoother)
abbrev Outer := Option (Fin 3)
abbrev Cojet := Outer → Slot → H

def reduce (u : Outer → H) : H := lower 1 (u none) - ∑ i, gradient i (u (some i))

def assemble (A : Cojet) : Phase :=
  let q := fun a => reduce fun i => A i a
  WithLp.toLp 2 (q none,-reduce (fun a => q (some a)))

theorem move (p : ℕ) (u w : H) : ⟪lower p u,w⟫ = ⟪u,lower p w⟫ := by
  rw [lp.inner_eq_tsum,lp.inner_eq_tsum]
  refine tsum_congr fun j => ?_
  simp only [lower,applyMul,Real.inner_apply]
  ring

theorem parts (p : ℕ) (u : Outer → H) (w : H) :
    ⟪lower p (reduce u),lower 1 w⟫ = ⟪lower (p+1) (u none),lower 1 w⟫ +
      ∑ i, ⟪lower (p+1) (u (some i)),gradient i w⟫ := by
  rw [reduce,map_sub,map_sum,inner_sub_left,sum_inner,TorusBessel.add,sub_eq_add_neg,
    ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← TorusBessel.commute,TorusGradient.skew,neg_neg,TorusBessel.commute,
    ← move,TorusBessel.add,add_comm 1 p]

theorem first (p : ℕ) (q : Slot → H) (w : Phase) :
    symplectic 0 (smoother p (WithLp.toLp 2 (q none,-reduce (fun i => q (some i))))) w =
      ∑ a, ⟪lower (p+1) (q a),lift w a⟫ := by
  change ⟪lower 0 w.snd,lower 1 (lower p (q none))⟫ -
    ⟪lower 0 (lower p (-reduce (fun i => q (some i)))),lower 1 w.fst⟫ = _
  rw [TorusSynthesis.lowerZero,TorusSynthesis.lowerZero,Fintype.sum_option,Fintype.sum_option,
    TorusBessel.add,add_comm 1 p,real_inner_comm,map_neg,inner_neg_left,sub_neg_eq_add,parts]
  rfl

def jetSlot (s : ℕ) (w : Phase) (i : Outer) (a : Slot) :=
  i.elim (lower s (lift w a)) (fun j => lower (s-1) (gradient j (lift w a)))

theorem adjoint (p : ℕ) (hs : 1 ≤ s) (A : Cojet) (w : Phase) :
    symplectic 0 (smoother p (assemble A)) (smoother s w) =
      ∑ i, ∑ a, ⟪lower (p+2) (A i a),jetSlot s w i a⟫ := by
  dsimp only [assemble]
  rw [first p (fun a => reduce (fun i => A i a)),Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  have b : lift (smoother s w) a = lower s (lift w a) := by
    rw [← ClockTangent.lowerGraph]
    rfl
  have k (x : H) : lower s x = lower 1 (lower (s-1) x) := by
    rw [TorusBessel.add,show 1+(s-1) = s by omega]
  rw [b,k,parts,Fintype.sum_option,← k]
  change _ + (∑ i, ⟪_,gradient i (lower (s-1) (lift w a))⟫) =
    _ + (∑ i, ⟪_,lower (s-1) (gradient i (lift w a))⟫)
  simp only [TorusBessel.commute]
  rfl

def reduceL : (Outer → H) →L[ℝ] H :=
  (lower 1).comp (ContinuousLinearMap.proj none) -
    ∑ i, (gradient i).comp (ContinuousLinearMap.proj (some i))

theorem reduceApply (u : Outer → H) : reduceL u = reduce u := by
  change _ - (∑ i, (gradient i).comp (ContinuousLinearMap.proj (some i))) u = _
  rw [FunLike.coe_sum,Finset.sum_apply]
  rfl

def combine : Cojet →L[ℝ] Phase :=
  let col := fun a => reduceL.comp (ContinuousLinearMap.pi (fun i =>
    (ContinuousLinearMap.proj a : (Slot → H) →L[ℝ] H).comp
      (ContinuousLinearMap.proj i : Cojet →L[ℝ] (Slot → H))))
  (WithLp.prodContinuousLinearEquiv 2 ℝ H H).symm.toContinuousLinearMap.comp
    ((col none).prod (-(reduceL.comp (ContinuousLinearMap.pi (fun j => col (some j))))))

theorem combineApply (A : Cojet) : combine A = assemble A := by
  change WithLp.toLp 2 (reduceL (fun i => A i none),-reduceL
    (fun a => reduceL (fun i => A i (some a)))) = _
  simp only [reduceApply]
  rfl
end Gravity.ClockSource
