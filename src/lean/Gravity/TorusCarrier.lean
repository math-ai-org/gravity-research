module
public import Gravity.TorusPositive

/-! Rewrite the constraint equation using the gradient flux.
The lower-order term is linear in the unknown and its gradient
for the fixed smooth metric. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusCarrier
open HarmonicJets (Index Vec)
open TorusPartial TorusSpacetime TorusCoordinateField TorusBianchi
open TorusRules TorusBalance TorusPositive TorusRicci
open scoped Matrix Topology

def grad (f : Event → ℝ) (i : Index) := diff i f
def state (f : Event → ℝ) (p : Event) : State := (f p,fun i => grad f i p)
def F (X : Field) (f : Event → ℝ) := raise X (grad f)
def force (X : Field) (p : Event) (v : State) :=
  -(∑ i, (diff i (dm X i) p * v.1 + dm X i p * v.2 i))

def linearWave (X : Field) (f : Event → ℝ) (p : Event) :=
  divergence X (grad f) p = force X p (state f p)

variable {I : Set ℝ} {X : Field} {p : Event} (s : Region I X) (t : p.1 ∈ I)
  {f : Event → ℝ} (a : smooth f p)

include s t

theorem dmSmooth (i : Index) : smooth (dm X i) p :=
  TorusRules.sum fun j => (metric s t i j).diff j

theorem wave (law : TorusConstraintWave.wave X p) (k : Index) :
    linearWave X (clock X k) p := by
  have h := TorusStressBalance.clockSmooth s t
  have e (i : Index) : raise X (TorusStressBalance.square (clock X) k) i =ᶠ[𝓝 p]
      fun q => -(dm X i q * clock X k q) := by
    filter_upwards [nearby s t] with q hq
    rw [TorusBalance.gauge s hq i,neg_mul,neg_neg]
    simp only [raise,TorusStressBalance.square,Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have b := law k
  rw [TorusStressBalance.subtract s t h,sub_eq_zero] at b
  refine b.trans ?_
  unfold divergence force
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [TorusRules.congr (e i),TorusRules.neg (mul (dmSmooth s t i) (h k)),
    diffMul (dmSmooth s t i) (h k)]
  rfl

def first (X : Field) (p : Event) (v : State) (i j : Index) :=
  ∑ k, diff i (m X j k) p * v.2 k
def second (X : Field) (f : Event → ℝ) (p : Event) (i j : Index) :=
  ∑ k, M X p j k * diff i (grad f k) p

include a

theorem smoothF (i : Index) : smooth (F X f i) p :=
  smoothRaise s t (fun j => a.diff j) i

theorem derivative (i j : Index) : diff i (F X f j) p =
    first X p (state f p) i j + second X f p i j := by
  have e (k : Index) : smooth (grad f k) p := a.diff k
  refine (diffSum (fun k => mul (metric s t j k) (e k)) i).trans ?_
  simp only [diffMul (metric s t j _) (e _),Finset.sum_add_distrib]
  rfl

def norm (X : Field) (f : Event → ℝ) (q : Event) :=
  (∑ i, grad f i q * F X f i q) + f q * f q
def lower (X : Field) (p : Event) (v : State) (i : Index) :=
  (∑ j, v.2 j * first X p v i j) + 2 * v.1 * v.2 i

theorem normSmooth : smooth (norm X f) p :=
  add (TorusRules.sum fun i => mul (a.diff i) (smoothF s t a i)) (mul a a)

omit s t a in
theorem identity (X : Field) (f : Event → ℝ) (p : Event) (i : Index) :
    (∑ j, grad f j p * second X f p i j) = ∑ j, diff i (grad f j) p * F X f j p := by
  simp only [second,F,raise,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
    by rw [symM X p k j]; ring

theorem normDerivative (i : Index) :
    diff i (norm X f) p = 2 * (∑ j, diff i (grad f j) p * F X f j p) +
      lower X p (state f p) i := by
  have e (j : Index) : smooth (grad f j) p := a.diff j
  have h (j : Index) := mul (e j) (smoothF s t a j)
  unfold norm
  rw [diffAdd (TorusRules.sum h) (mul a a),diffSum h,diffMul a a]
  simp only [diffMul (e _) (smoothF s t a _),derivative s t a,mul_add,
    Finset.sum_add_distrib,identity X f p]
  simp only [lower,state,grad]
  ring


omit s t in
theorem cancel (X : Field) :
    (∑ i, second X f p i 0 * F X f i p) =
      ∑ j, M X p 0 j * (∑ i, diff j (grad f i) p * F X f i p) := by
  simp only [second,Finset.sum_mul,Finset.mul_sum,grad]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
    by rw [commute a i j,mul_assoc]
end Gravity.TorusCarrier
