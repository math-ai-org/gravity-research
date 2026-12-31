module
public import Gravity.TorusJet

/-! Conjugation by 1 − Δ. All differences from the original operator
factor through a full order of smoothing. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusBessel
open TorusModes TorusGradient TorusOrbit TorusGenerator TorusFlux TorusWave
open SpatialEnergy
open scoped ContDiff

theorem reflectFactor (s : ℕ) (j : Label) : factor s (reverse j) = factor s j := by
  simp [factor,weight,frequency,reflect]

theorem injective (s : ℕ) : Function.Injective (lower s) := by
  intro p q h
  refine lp.ext (funext fun j => ?_)
  have e := DFunLike.congr_fun h j
  rw [lower,applyMul,applyMul] at e
  exact mul_left_cancel₀ (inv_ne_zero (pos _ _).ne') e

theorem add (s r : ℕ) (u : H) : lower s (lower r u) = lower (s+r) u := by
  refine lp.ext (funext fun j => ?_)
  simp only [lower,applyMul,factor,pow_add,mul_inv_rev]
  ring

theorem commute (i : Axis) (s : ℕ) (u : H) :
    gradient i (lower s u) = lower s (gradient i u) := by
  refine lp.ext (funext fun j => ?_)
  rw [coeff,lower,applyMul,reflectFactor,applyMul,coeff]
  ring

theorem derive (i : Axis) (u : H) : Derivative i (lower 1 u) (gradient i u) := by
  intro j
  rw [coeff,lower,applyMul,reflectFactor,ratio]
  ring

theorem combine {i : Axis} {x y u v : H} (h : Derivative i x u) (k : Derivative i y v) :
    Derivative i (x+y) (u+v) := by
  intro j
  change u j + v j = component i j * (x (reverse j) + y (reverse j))
  rw [h,k,mul_add]

theorem reconstruct {u : H} {v w : Axis → H} (dv : ∀ i, Derivative i u (v i))
    (dw : ∀ i, Derivative i (v i) (w i)) : lower 2 (u - ∑ i, w i) = u := by
  refine lp.ext (funext fun j => ?_)
  have e : (∑ i, w i : H) j = -(frequency j ^ 2) * u j := by
    rw [FunLike.coe_sum,Finset.sum_apply,← symbolSquare,← Finset.sum_neg_distrib,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [dw,dv,show reverse (reverse j) = j by change (- -j.1,j.2) = j; simp,
      show component i (reverse j) = -component i j by simp [component,reflect]]
    ring
  rw [lower,applyMul]
  change (factor 2 j)⁻¹ * (u j - (∑ i, w i : H) j) = _
  rw [e,factor,weight,Real.sq_sqrt (by positivity)]
  field_simp
  ring

theorem laplacian (x : H) : lower 2 x - ∑ i, gradient i (gradient i x) = x := by
  apply injective 2
  apply reconstruct (v := fun i => gradient i (lower 1 x))
  · intro i
    rw [← show lower 1 (lower 1 x) = lower 2 x from add 1 1 x]
    exact derive i _
  · intro i
    rw [commute]
    exact derive i _

def correction (A : Op H) : Op H :=
  -∑ i, ((diff i A).comp (gradient i) + (diff i A).comp (gradient i) +
    (diff i (diff i A)).comp (lower 1))

def step (A : Op H) : Op H := A + (correction A).comp (lower 1)

variable {I : Set ℝ} {A : ℝ → Op H} {t : ℝ}

theorem smoothCorrection (h : Smooth I A ∞) :
    Smooth I (fun t => correction (A t)) ∞ := by
  have part (i : Axis) := (TorusJet.smoothDiff h i).comp (TorusJet.direction i)
  have fin := smoothSum (fun i t => ((diff i (A t)).comp (gradient i) +
    (diff i (A t)).comp (gradient i) + (diff i (diff i (A t))).comp (lower 1)))
    (fun i => ((part i).add (part i)).add
      ((TorusJet.smoothDiff (TorusJet.smoothDiff h i) i).comp (TorusJet.weight 1)))
  unfold correction
  simpa only [neg_one_smul] using fin.scale (-1)

theorem smoothStep (h : Smooth I A ∞) : Smooth I (fun t => step (A t)) ∞ :=
  h.add ((smoothCorrection h).comp (TorusJet.weight 1))


theorem stepLaw (h : Smooth I A ∞) (ht : t ∈ I) (x : H) :
    lower 2 (step (A t) x) = A t (lower 2 x) := by
  let u := lower 2 x
  let v := fun i => gradient i (lower 1 x)
  let w := fun i => gradient i (gradient i x)
  have du (i : Axis) : Derivative i u (v i) := by
    unfold u v
    rw [← show lower 1 (lower 1 x) = lower 2 x from add 1 1 x]
    exact derive i _
  have dv (i : Axis) : Derivative i (v i) (w i) := by
    unfold v w
    rw [commute]
    exact derive i _
  let D := fun i => diff i (A t)
  let R := fun i => D i (v i) + D i (v i) + diff i (D i) u
  have da := TorusJet.atTime h ht
  have dr (i : Axis) : Derivative i (A t (v i) + D i u) (A t (w i) + R i) := by
    have e := combine (product da (dv i))
      (product (TorusJet.atTime (TorusJet.smoothDiff h i) ht) (du i))
    have eq : A t (w i) + R i = A t (w i) + D i (v i) + (D i (v i) + diff i (D i) u) := by
      unfold R
      abel
    rw [eq]
    exact e
  have e := reconstruct (fun i => product da (du i)) dr
  rw [Finset.sum_add_distrib,← map_sum,← sub_sub,← map_sub,
    show u - ∑ i, w i = x from laplacian x] at e
  have re : correction (A t) (lower 1 x) = -∑ i, R i := by
    change -((∑ i, ((D i).comp (gradient i) + (D i).comp (gradient i) +
      (diff i (D i)).comp (lower 1))) (lower 1 x)) = _
    rw [FunLike.coe_sum,Finset.sum_apply]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    change D i (v i) + D i (v i) + diff i (D i) (lower 1 (lower 1 x)) = _
    rw [add]
  change lower 2 (A t x + correction (A t) (lower 1 x)) = _
  rw [re,← sub_eq_add_neg]
  exact e


def lifted : ℕ → Op H → Op H
  | 0, a => a
  | n+1, a => step (lifted n a)

def adjustment : ℕ → Op H → Op H
  | 0, _ => 0
  | n+1, a => adjustment n a + correction (lifted n a)

theorem smoothLifted (h : Smooth I A ∞) (n : ℕ) :
    Smooth I (fun t => lifted n (A t)) ∞ := by
  induction n with
  | zero => exact h
  | succ _ ih => exact smoothStep ih

theorem smoothAdjustment (h : Smooth I A ∞) (n : ℕ) :
    Smooth I (fun t => adjustment n (A t)) ∞ := by
  induction n with
  | zero => exact fixed 0 fun _ _ => map_zero _
  | succ n ih => exact ih.add (smoothCorrection (smoothLifted h n))

theorem conjugation (h : Smooth I A ∞) (ht : t ∈ I) (n : ℕ) (x : H) :
    lower (2*n) (lifted n (A t) x) = A t (lower (2*n) x) := by
  induction n generalizing x with
  | zero => simp only [mul_zero,lifted,TorusSynthesis.lowerZero]
  | succ n ih =>
    rw [Nat.mul_succ,← add,lifted,stepLaw (smoothLifted h n) ht,ih,add]

theorem split (n : ℕ) (a : Op H) (x : H) :
    lifted n a x = a x + adjustment n a (lower 1 x) := by
  induction n with
  | zero => simp [lifted,adjustment]
  | succ n ih =>
    change lifted n a x + correction (lifted n a) (lower 1 x) =
      a x + (adjustment n a (lower 1 x) + correction (lifted n a) (lower 1 x))
    rw [ih,add_assoc]

end Gravity.TorusBessel
