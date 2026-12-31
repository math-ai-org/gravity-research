module
public import Gravity.TorusWaveOrbit
public import Gravity.TorusBessel

/-! A row acts on momentum, field, and three gradient slots. Reweight
each column by the same Sobolev operator. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusRows
open TorusModes TorusGraph TorusWave TorusWaveOrbit TorusOrbit TorusBessel TorusFlux
open SpatialEnergy TorusGenerator
open scoped ContDiff

def entry (A : Row) (a : Slot) : Op H := A.comp (inject a)

def join (f : Slot → Op H) : Row := ∑ a, (f a).comp (slot a)

theorem value (f : Slot → Op H) (x : G) : join f x = ∑ a, f a (x a) := by
  rw [join,FunLike.coe_sum,Finset.sum_apply]
  rfl

theorem split (A : Row) (x : G) : ∑ a, entry A a (x a) = A x := by
  have e : (∑ a, inject a (x a)) = x := by
    apply PiLp.ext
    intro i
    change slot i (∑ a, inject a (x a)) = x i
    rw [map_sum,Finset.sum_eq_single i]
    · change (if i = i then ContinuousLinearMap.id ℝ H else 0) (x i) = _
      rw [ite_eq_left rfl]
      rfl
    · intro j _ hj
      change (if i = j then ContinuousLinearMap.id ℝ H else 0) (x j) = _
      rw [ite_eq_right (Ne.symm hj)]
      rfl
    · simp
  exact (map_sum A (fun a => inject a (x a)) Finset.univ).symm.trans (congrArg A e)

def weighted (n : ℕ) (A : Row) := join fun a => lifted n (entry A a)
def error (n : ℕ) (A : Row) := join fun a => adjustment n (entry A a)
def derivative (n : ℕ) (i : Axis) (A : Row) :=
  join fun a => diff i (lifted n (entry A a))

def lowerAll (s : ℕ) : Op G := blocks fun a => (lower s).comp (slot a)

theorem difference (n : ℕ) (A : Row) (x : G) :
    weighted n A x = A x + error n A (TorusPrincipal.soften x) := by
  simp only [weighted,error,value,TorusBessel.split,Finset.sum_add_distrib,split]
  rfl

variable {I : Set ℝ} {A : ℝ → Row} {t : ℝ}

theorem smoothJoin (f : ℝ → Slot → Op H) (h : ∀ a, Smooth I (fun t => f t a) ∞) :
    Smooth I (fun t => join (f t)) ∞ :=
  smoothSum (fun a t => (f t a).comp (slot a)) fun a => (h a).comp (proj a)

theorem entries (h : Smooth I A ∞) (a : Slot) : Smooth I (fun t => entry (A t) a) ∞ :=
  h.comp (inclusion a)

theorem smoothWeighted (h : Smooth I A ∞) (n : ℕ) : Smooth I (fun t => weighted n (A t)) ∞ :=
  smoothJoin _ fun a => smoothLifted (entries h a) n

theorem smoothError (h : Smooth I A ∞) (n : ℕ) : Smooth I (fun t => error n (A t)) ∞ :=
  smoothJoin _ fun a => smoothAdjustment (entries h a) n

theorem smoothDerivative (h : Smooth I A ∞) (n : ℕ) (i : Axis) :
    Smooth I (fun t => derivative n i (A t)) ∞ :=
  smoothJoin _ fun a => TorusJet.smoothDiff (smoothLifted (entries h a) n) i

theorem conjugation (h : Smooth I A ∞) (ht : t ∈ I) (n : ℕ) (x : G) :
    lower (2*n) (weighted n (A t) x) = A t (lowerAll (2*n) x) := by
  rw [weighted,value,map_sum,← split (A t)]
  exact Finset.sum_congr rfl fun a _ => TorusBessel.conjugation (entries h a) ht n _

theorem rule (h : Smooth I A ∞) (ht : t ∈ I) (n : ℕ) (i : Axis) :
    Commutator i (weighted n (A t)) (derivative n i (A t)) := by
  intro y z hz j
  have g (a : Slot) := TorusGenerator.product
    (TorusJet.atTime (smoothLifted (entries h a) n) ht)
    (show Derivative i (lift y a) (z i a) from hz i a) j
  rw [weighted,derivative,value,value,value,← Finset.sum_add_distrib,FunLike.coe_sum,
    FunLike.coe_sum,Finset.sum_apply,Finset.sum_apply,Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => g a

end Gravity.TorusRows
