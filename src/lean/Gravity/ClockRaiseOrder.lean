module
public import Gravity.ClockTangentWeights
public import Gravity.TorusProduct

/-! Shift a smooth multiplication operator by one Sobolev order at a
time. This includes the odd intermediate order in two consecutive
applications of the linearized Hamiltonian. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockOrder
open TorusModes TorusGraph TorusWave TorusOrbit TorusWaveOrbit TorusGenerator
open SpatialEnergy TorusGradient TorusRows
open Set Filter Topology
open scoped ContDiff
variable {I : Set ℝ} {t : ℝ} {A : ℝ → Op H} {B : ℝ → Op G}

def raiseOne (a : Op H) : Op H :=
  (lower 1).comp (a.comp (lower 1)) -
    ∑ i, (gradient i).comp (a.comp (gradient i) + (diff i a).comp (lower 1))

theorem raiseOneLaw (h : Smooth I A ∞) (ht : t ∈ I) (x : H) :
    lower 1 (raiseOne (A t) x) = A t (lower 1 x) := by
  have d (i : Axis) := TorusGenerator.product (TorusJet.atTime h ht) (TorusBessel.derive i x)
  rw [raiseOne,FunLike.coe_sub,Pi.sub_apply,FunLike.coe_sum,Finset.sum_apply]
  exact (TorusProduct.recover _ _ d).1

theorem smoothOne (h : Smooth I A ∞) : Smooth I (fun t => raiseOne (A t)) ∞ :=
  ((TorusJet.weight 1).comp (h.comp (TorusJet.weight 1))).sub
    (smoothSum (fun i t => (gradient i).comp ((A t).comp (gradient i) + (diff i (A t)).comp (lower 1)))
      fun i => (TorusJet.direction i).comp ((h.comp (TorusJet.direction i)).add
        ((TorusJet.smoothDiff h i).comp (TorusJet.weight 1))))

def raiseBy (r : ℕ) := raiseOne^[r]

theorem smoothRaise (h : Smooth I A ∞) (r : ℕ) : Smooth I (fun t => raiseBy r (A t)) ∞ := by
  induction r with
  | zero => exact h
  | succ r ih =>
    simp only [raiseBy,Function.iterate_succ_apply']
    exact smoothOne ih

theorem raiseLaw (h : Smooth I A ∞) (ht : t ∈ I) (r : ℕ) (x : H) :
    lower r (raiseBy r (A t) x) = A t (lower r x) := by
  induction r generalizing x with
  | zero => simp only [TorusSynthesis.lowerZero]; rfl
  | succ r ih =>
    rw [show raiseBy (r+1) (A t) = raiseOne (raiseBy r (A t)) from
      Function.iterate_succ_apply' _ _ _,← TorusBessel.add,raiseOneLaw (smoothRaise h r) ht,ih,
      TorusBessel.add]

def lifted (r : ℕ) (a : Op G) : Op G :=
  blocks fun j => TorusRows.join fun i => raiseBy r (entry ((slot j).comp a) i)

theorem smoothLifted (h : Smooth I B ∞) (r : ℕ) :
    Smooth I (fun t => lifted r (B t)) ∞ :=
  rows _ fun j => smoothJoin _ fun i => smoothRaise (entries ((proj j).comp h) i) r

theorem drop (h : Smooth I B ∞) (ht : t ∈ I) (r : ℕ) (x : G) :
    lowerAll r (lifted r (B t) x) = B t (lowerAll r x) := by
  apply PiLp.ext
  intro j
  change lower r (TorusRows.join (fun i => raiseBy r (entry ((slot j).comp (B t)) i)) x) =
    (slot j).comp (B t) (lowerAll r x)
  rw [TorusRows.value,map_sum,← TorusRows.split ((slot j).comp (B t))]
  exact Finset.sum_congr rfl fun i _ => raiseLaw (entries ((proj j).comp h) i) ht r (x i)
end Gravity.ClockOrder
