module
public import Gravity.ClockDisplacement

/-! In a coordinate chart A is the inverse metric, G and E are the
first and second derivatives of half the metric, u and S those of
the scalar. The algebraic terms of the density have no jet derivative. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockKinetic.Jet
open MeasureTheory Filter Topology Set
open scoped ContDiff

abbrev Triple := I → Matrix3
abbrev Quad := I → Triple
abbrev First := Triple × (I → ℝ)
abbrev Second := Quad × Matrix3
abbrev Spatial := First × Second

def lower (G : Triple) (a i j : I) := G i a j + G j a i - G a i j
def christ (A : Matrix3) (G : Triple) (a i j : I) :=
  ∑ d, A a d * lower G d i j

def inverseD (A : Matrix3) (G : Triple) (l a d : I) :=
  -2 * ∑ p, ∑ q, A a p * G l p q * A q d

def christD (A : Matrix3) (G : Triple) (E : Quad) (l a i j : I) :=
  christ A (E l) a i j + ∑ d, inverseD A G l a d * lower G d i j

def curv (A : Matrix3) (G : Triple) (E : Quad) (i j : I) :=
  ∑ a, (christD A G E a a i j - christD A G E j a i a +
    ∑ d, (christ A G a i j * christ A G d a d - christ A G a i d * christ A G d j a))

variable (b c e : ℝ) (k : Matrix3) (v : ℝ)

def potential (A : Matrix3) (w : Spatial) :=
  ∑ i, ∑ j, A i j * (-b * curv A w.1.1 w.2.1 i j -
    e * (w.2.2 j i - ∑ a, christ A w.1.1 a i j * w.1.2 a) -
    c * (w.1.2 i * w.1.2 j))

def leading (A : Matrix3) (w : Second) :=
  ∑ i, ∑ j, A i j *
    (-b * (∑ a, (christ A (w.1 a) a i j - christ A (w.1 j) a i a)) - e * w.2 j i)

def firstJet (n : I → ℝ) : First := (fun i => n i • k, v • n)
def secondJet (H : Matrix3) : Second := (fun i j => H i j • k, v • H)

theorem christAdd (A : Matrix3) (G D : Triple) (t : ℝ) (a i j : I) :
    christ A (G + t • D) a i j = christ A G a i j + t * christ A D a i j := by
  simp only [christ,lower,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem principalChange (A : Matrix3) (w : Spatial) (h : Second) (t : ℝ) :
    potential b c e A (w.1, w.2+t • h) =
      potential b c e A w + t * leading b e A h := by
  have r (i j : I) :
      curv A w.1.1 (w.2.1+t • h.1) i j = curv A w.1.1 w.2.1 i j +
        t * ∑ a, (christ A (h.1 a) a i j - christ A (h.1 j) a i a) := by
    simp only [curv,christD,Pi.add_apply,Pi.smul_apply,christAdd,Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  unfold potential leading
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun _ _ => ?_
  simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul,r]
  ring

set_option maxHeartbeats 1000000 in
theorem smoothPotential :
    ContDiff ℝ ∞ (fun p : Matrix3 × Spatial => potential b c e p.1 p.2) := by
  unfold potential curv christD inverseD christ lower
  fun_prop

theorem smoothLeading (w : Second) : ContDiff ℝ ∞ (fun A => leading b e A w) := by
  unfold leading christ
  fun_prop

end Gravity.ClockKinetic.Jet
