module
public import Gravity.TorusShift

/-! Regularity of operator families under simultaneous time variation
and conjugation by translations. Translation itself need not be
operator-norm continuous. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusOrbit
open TorusModes TorusTranslation TorusGraph ScalarLocalization SpatialEnergy
open scoped RealInnerProductSpace ContDiff

class Moves (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] where
  push : Patch → X →L[ℝ] X
  nil : ∀ x, push 0 x = x
  add : ∀ v w x, push v (push w x) = push (v+w) x
  norm : ∀ w x, ‖push w x‖ = ‖x‖

instance : Moves H := ⟨rotate,TorusShift.rotateZero,TorusShift.rotateAdd,normRotate⟩
instance : Moves G where
  push := translate
  nil _ := PiLp.ext fun _ => TorusShift.rotateZero _
  add v w _ := PiLp.ext fun _ => TorusShift.rotateAdd v w _
  norm := iso

variable {X Y Z : Type} [NormedAddCommGroup X] [NormedAddCommGroup Y] [NormedAddCommGroup Z]
  [NormedSpace ℝ X] [NormedSpace ℝ Y] [NormedSpace ℝ Z] [Moves X] [Moves Y] [Moves Z]
open Moves (push)

def turn (w : Patch) (a : X →L[ℝ] Y) : X →L[ℝ] Y :=
  (push w).comp (a.comp (push (-w)))

theorem atZero (a : X →L[ℝ] Y) : turn 0 a = a := by
  apply ContinuousLinearMap.ext
  intro x
  simp only [turn,ContinuousLinearMap.comp_apply,neg_zero,Moves.nil]

theorem turnAdd (v w : Patch) (a : X →L[ℝ] Y) : turn v (turn w a) = turn (v+w) a := by
  apply ContinuousLinearMap.ext
  intro x
  simp only [turn,ContinuousLinearMap.comp_apply,Moves.add,neg_add_rev]

theorem cancel (w : Patch) (x : X) : push (-w) (push w x) = x := by
  rw [Moves.add,neg_add_cancel,Moves.nil]

theorem cancelRight (w : Patch) (x : X) : push w (push (-w) x) = x := by
  rw [Moves.add,add_neg_cancel,Moves.nil]

def conjugate (w : Patch) : (X →L[ℝ] Y) →L[ℝ] (X →L[ℝ] Y) :=
  ((ContinuousLinearMap.compL ℝ X Y Y) (push w)).comp
    ((ContinuousLinearMap.compL ℝ X X Y).flip (push (-w)))

theorem conjugateBound (w : Patch) (a : X →L[ℝ] Y) : ‖conjugate w a‖ ≤ ‖a‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  change ‖push w (a (push (-w) x))‖ ≤ _
  rw [Moves.norm]
  simpa only [Moves.norm] using a.le_opNorm (push (-w) x)

theorem compose (w : Patch) (a : Y →L[ℝ] Z) (b : X →L[ℝ] Y) :
    turn w (a.comp b) = (turn w a).comp (turn w b) := by
  apply ContinuousLinearMap.ext
  intro x
  simp only [turn,ContinuousLinearMap.comp_apply,cancel]

theorem inverse (w : Patch) (a : X →L[ℝ] Y) (ha : a.IsInvertible) :
    turn w a.inverse = (turn w a).inverse := by
  have r : (turn w a).comp (turn w a.inverse) = .id ℝ Y := by
    rw [← compose]
    apply ContinuousLinearMap.ext
    intro x
    change push w (a (a.inverse (push (-w) x))) = x
    rw [← (ha.inverse_apply_eq.mp rfl : push (-w) x = _),cancelRight]
  have l : (turn w a.inverse).comp (turn w a) = .id ℝ X := by
    rw [← compose]
    apply ContinuousLinearMap.ext
    intro x
    change push w (a.inverse (a (push (-w) x))) = x
    rw [ha.inverse_apply_eq.mpr rfl,cancelRight]
  let e := ContinuousLinearEquiv.ofContinuousLinearMap _ _ r l
  exact (ContinuousLinearMap.inverse_equiv e).symm

def orbit (f : ℝ → X →L[ℝ] Y) (p : ℝ × Patch) := turn p.2 (f p.1)
def Smooth (I : Set ℝ) (f : ℝ → X →L[ℝ] Y) (n : WithTop ℕ∞ := 1) :=
  ∀ t ∈ I, ContDiffAt ℝ n (orbit f) (t,0)

variable {n : WithTop ℕ∞} {I : Set ℝ} {a b : ℝ → X →L[ℝ] Y}

theorem Smooth.time (h : Smooth I a n) {t : ℝ} (ht : t ∈ I) : ContDiffAt ℝ n a t := by
  have e : (orbit a) ∘ (fun r => (r,(0:Patch))) = a := funext fun _ => atZero _
  exact e ▸ (h t ht).comp t (contDiffAt_id.prodMk contDiffAt_const)

theorem Smooth.comp {d : ℝ → Y →L[ℝ] Z} (h : Smooth I d n) (k : Smooth I a n) :
    Smooth I (fun t => (d t).comp (a t)) n := by
  intro t ht
  have e : orbit (fun t => (d t).comp (a t)) = fun p => (orbit d p).comp (orbit a p) :=
    funext fun p => compose p.2 _ _
  rw [e]
  exact (h t ht).clm_comp (k t ht)

theorem Smooth.inv [CompleteSpace X] (h : Smooth I a n) (ha : ∀ t, (a t).IsInvertible) :
    Smooth I (fun t => (a t).inverse) n := by
  intro t ht
  have ok : (orbit a (t,0)).IsInvertible := by rw [orbit,atZero]; exact ha t
  have e : orbit (fun t => (a t).inverse) = ContinuousLinearMap.inverse ∘ orbit a :=
    funext fun p => inverse p.2 _ (ha _)
  rw [e]
  exact ok.contDiffAt_map_inverse.comp _ (h t ht)

theorem Smooth.add (h : Smooth I a n) (k : Smooth I b n) :
    Smooth I (fun t => a t + b t) n := by
  intro t ht
  have e : orbit (fun t => a t + b t) = orbit a + orbit b :=
    funext fun p => map_add (conjugate p.2) (a p.1) (b p.1)
  rw [e]
  exact (h t ht).add (k t ht)

theorem Smooth.sub (h : Smooth I a n) (k : Smooth I b n) :
    Smooth I (fun t => a t - b t) n := by
  intro t ht
  have e : orbit (fun t => a t - b t) = orbit a - orbit b :=
    funext fun p => map_sub (conjugate p.2) (a p.1) (b p.1)
  rw [e]
  exact (h t ht).sub (k t ht)

theorem Smooth.scale (h : Smooth I a n) (k : ℝ) : Smooth I (fun t => k • a t) n := by
  intro t ht
  have e : orbit (fun t => k • a t) = k • orbit a :=
    funext fun p => map_smul (conjugate p.2) k (a p.1)
  rw [e]
  exact contDiffAt_const.smul (h t ht)


theorem smoothSum {ι : Type} [Fintype ι] (f : ι → ℝ → X →L[ℝ] Y)
    (h : ∀ i, Smooth I (f i) n) : Smooth I (fun t => ∑ i, f i t) n := by
  intro t ht
  have e : orbit (fun t => ∑ i, f i t) = fun p => ∑ i, orbit (f i) p :=
    funext fun p => map_sum (conjugate p.2) _ _
  rw [e]
  exact ContDiffAt.sum (fun i _ => h i t ht)

theorem fixed (A : X →L[ℝ] Y) (h : ∀ w x, push w (A x) = A (push w x)) :
    Smooth I (fun _ => A) n := by
  intro t _
  have e : orbit (fun _ => A) = fun _ => A := by
    funext p
    apply ContinuousLinearMap.ext
    intro x
    change push p.2 (A (push (-p.2) x)) = A x
    rw [h,cancelRight]
  rw [e]
  exact contDiffAt_const

theorem multiplier {m : ℝ → TorusMultiplication.MatrixField}
    (h : ∀ t ∈ I, ContDiffAt ℝ n
      (fun p : ℝ × Patch => TorusShift.move p.2 (m p.1)) (t,0)) :
    Smooth I (fun t => TorusMultiplication.operator (m t)) n := by
  intro t ht
  have e : orbit (fun t => TorusMultiplication.operator (m t)) =
      TorusMultiplication.operator ∘ (fun p => TorusShift.move p.2 (m p.1)) := by
    funext p
    apply ContinuousLinearMap.ext
    intro x
    change rotate p.2 (TorusMultiplication.operator (m p.1) (rotate (-p.2) x)) = _
    rw [TorusShift.transport,TorusShift.rotateAdd,add_neg_cancel,TorusShift.rotateZero]
    rfl
  rw [e]
  exact TorusMultiplication.operator.contDiff.contDiffAt.comp _ (h t ht)


theorem innerPush (w : Patch) (x y : G) : ⟪push w x,y⟫ = ⟪x,push (-w) y⟫ := by
  let U : G →ₗᵢ[ℝ] G := ⟨(push w).toLinearMap,Moves.norm w⟩
  have e : ⟪push w x,push w (push (-w) y)⟫ = ⟪x,push (-w) y⟫ := U.inner_map_map x _
  rwa [cancelRight] at e

theorem adjoint (w : Patch) (A : Op G) :
    turn w A.adjoint = (turn w A).adjoint := by
  apply ContinuousLinearMap.ext
  intro y
  apply ext_inner_right ℝ
  intro x
  change ⟪push w (A.adjoint (push (-w) y)),x⟫ = _
  rw [innerPush,ContinuousLinearMap.adjoint_inner_left,ContinuousLinearMap.adjoint_inner_left,
    innerPush,neg_neg]
  rfl

theorem Smooth.adjoint {f : ℝ → Op G} (h : Smooth I f n) :
    Smooth I (fun t => (f t).adjoint) n := by
  let L : Op G →L[ℝ] Op G := ContinuousLinearMap.adjoint.toContinuousLinearEquiv.toContinuousLinearMap
  intro t ht
  have e : orbit (fun t => (f t).adjoint) = L ∘ orbit f :=
    funext fun p => TorusOrbit.adjoint p.2 (f p.1)
  rw [e]
  exact L.contDiff.contDiffAt.comp _ (h t ht)

end Gravity.TorusOrbit
