module
public import Gravity.TorusBalance

/-! The trace-reversed scalar stress obeys the same balance law
as the Ricci tensor. For the gauge correction the balance law
reduces to a scalar divergence equation for each component. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusStressBalance
open HarmonicJets (Index)
open TorusSpacetime TorusPartial TorusCoordinateField TorusBianchi
open TorusRicci TorusRules TorusBalance
open scoped Topology

def square (u : Vector) (i j : Index) (p : Event) := u i p * u j p
def strain (u : Vector) (i j : Index) (p : Event) := diff i (u j) p + diff j (u i) p
def column (u : Vector) (k i : Index) := diff i (u k)
def row (u : Vector) (k i : Index) := diff k (u i)
def shrink (u : Vector) (k i : Index) (p : Event) :=
  diff i (u k) p - u k p * u i p

variable {X : Field} {I : Set ℝ} {p : Event} {u : Vector} (s : Region I X) (t : p.1 ∈ I)

theorem double (X : Field) (p : Event) (f : Index → Index → ℝ) :
    (∑ i, ∑ j, M X p i j * (f i j + f j i)) = 2 * ∑ i, ∑ j, M X p i j * f i j := by
  simp only [mul_add,Finset.sum_add_distrib,exchange X p f,two_mul]

theorem squareDerivative (X : Field) (a : ∀ i, smooth (u i) p) (k : Index) :
    (∑ i, ∑ j, M X p i j * diff k (square u i j) p) =
      2 * ∑ i, ∑ j, M X p i j * (diff k (u i) p * u j p) := by
  rw [← double X p (fun i j => diff k (u i) p * u j p)]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  unfold square
  rw [diffMul (a i) (a j),mul_comm (u i p)]

theorem strainDerivative (X : Field) (a : ∀ i, smooth (u i) p) (k : Index) :
    (∑ i, ∑ j, M X p i j * diff k (strain u i j) p) =
      2 * ∑ i, ∑ j, M X p i j * diff i (row u k j) p := by
  rw [← double X p (fun i j => diff i (row u k j) p)]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  unfold strain
  rw [diffAdd ((a j).diff i) ((a i).diff j),commute (a j) k i,commute (a i) k j]
  rfl

include s t

theorem transport (a : ∀ i, smooth (u i) p) (k : Index) :
    divergence X (square u k) p =
      (∑ i, ∑ j, M X p i j * (diff i (u k) p * u j p)) +
      u k p * divergence X u p := by
  unfold square
  rw [expand s t (fun i => mul (a k) (a i)),expand s t a]
  simp only [diffMul (a k) (a _),mul_add,Finset.sum_add_distrib,Finset.mul_sum]
  have e (i : Index) : dm X i p * (u k p * u i p) = u k p * (dm X i p * u i p) := by ring
  have f (i j : Index) : M X p i j * (u k p * diff i (u j) p) =
      u k p * (M X p i j * diff i (u j) p) := by ring
  simp only [e,f]
  ring

theorem scalar (eq : TorusCurrent.wave X p.1) (k : Index) :
    balance X (square (gradient X)) k p = 0 := by
  have a := gradientSmooth s t
  have e : (∑ i, ∑ j, M X p i j * (diff i (gradient X k) p * gradient X j p)) =
      ∑ i, ∑ j, M X p i j * (diff k (gradient X i) p * gradient X j p) :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun _ _ => by rw [mixed s t i k]
  rw [balance,squareDerivative X a,add_comm,← expand s t (u := square (gradient X) k)
    (fun j => mul (a k) (a j)),transport s t a,wave s t eq,e,mul_zero,add_zero,sub_self]


theorem split (a : ∀ i, smooth (u i) p) (k : Index) :
    balance X (strain u) k p = 2 * (divergence X (column u k) p +
      ∑ i, dm X i p * diff k (u i) p) := by
  rw [balance,strainDerivative X a,expand s t (u := column u k) (fun i => (a k).diff i)]
  unfold strain row column
  simp only [diffAdd ((a _).diff k) ((a k).diff _),mul_add,Finset.sum_add_distrib]
  ring

theorem clockSmooth (i : Index) : smooth (clock X i) p :=
  smoothClock (jetSmooth s.hi s.h t) (s.chart _ t) i

theorem lower (k : Index) :
    (∑ i, dm X i p * diff k (clock X i) p) =
      -(∑ i, ∑ j, M X p i j * (diff k (clock X i) p * clock X j p)) := by
  simp only [TorusBalance.gauge s t,raise,neg_mul,Finset.sum_neg_distrib,Finset.sum_mul]
  exact congrArg Neg.neg (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring)

theorem subtract (a : ∀ i, smooth (u i) p) (k : Index) :
    divergence X (shrink u k) p =
      divergence X (column u k) p - divergence X (square u k) p := by
  have e (i : Index) : raise X (shrink u k) i =
      fun q => raise X (column u k) i q - raise X (square u k) i q := by
    funext q
    simp only [raise,shrink,column,square,mul_sub,Finset.sum_sub_distrib]
  unfold divergence
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [e,diffSub (smoothRaise s t (u := column u k) (fun j => (a k).diff j) i)
    (smoothRaise s t (u := square u k) (fun j => mul (a k) (a j)) i)]

theorem gaugeBalance (k : Index) :
    balance X (strain (clock X)) k p - balance X (square (clock X)) k p =
      2 * divergence X (shrink (clock X) k) p := by
  have a := clockSmooth s t
  rw [split s t a,lower s t,balance,squareDerivative X a,subtract s t a,
    expand s t (u := square (clock X) k) (fun i => mul (a k) (a i))]
  ring
end Gravity.TorusStressBalance
