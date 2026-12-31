module
public import Gravity.TorusWave

/-! The differential of the normal velocity changes one of the five
slots. The momentum block of its inverse is the kinetic operator times
the lapse. Terms from the background, shift and spatial derivatives
enter the other columns, which need no sign condition. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusJacobian
open TorusModes TorusGraph TorusWave SpatialEnergy

def put : H →L[ℝ] G :=
  let B : Slot → H →L[ℝ] H := fun a => if a = none then .id ℝ H else 0
  let A : H →ₗ[ℝ] G := {
    toFun := fun x => WithLp.toLp 2 fun i => B i x
    map_add' := fun _ _ => PiLp.ext fun i => map_add (B i) _ _
    map_smul' := fun _ _ => PiLp.ext fun i => map_smul (B i) _ _ }
  { A with cont := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => (B i).continuous) }

theorem get (x : H) : slot none (put x) = x := rfl

def rest : Op G := .id ℝ G - put.comp (slot none)

theorem restZero (x : G) : slot none (rest x) = 0 := by
  change slot none (x - put (slot none x)) = 0
  rw [map_sub,get,sub_self]

theorem restPut (x : H) : rest (put x) = 0 := sub_self _

theorem restId (x : G) : rest (rest x) = rest x := by
  change rest (x - put (slot none x)) = rest x
  rw [map_sub,restPut,sub_zero]

theorem split (x : G) : rest x + put (slot none x) = x := sub_add_cancel _ _

structure Data where
  lapse : Op H
  kinetic : Op H
  cross : G →L[ℝ] H
  time : lapse.IsInvertible
  hessian : kinetic.IsInvertible

variable (D : Data)

def mass := D.kinetic.comp D.lapse

theorem invertible : (mass D).IsInvertible := D.hessian.comp D.time

def forward : Op G :=
  rest + put.comp ((mass D).inverse.comp (slot none - D.cross.comp rest))

def backward : Op G := rest + put.comp ((mass D).comp (slot none) + D.cross.comp rest)

theorem law (x y : G) : forward D x = y ↔
    rest y = rest x ∧ slot none x = mass D (slot none y) + D.cross (rest x) := by
  change rest x + put ((mass D).inverse (slot none x - D.cross (rest x))) = y ↔ _
  constructor
  · rintro rfl
    rw [map_add,restId,restPut,add_zero,map_add,restZero,get,zero_add]
    exact ⟨rfl,sub_eq_iff_eq_add.mp ((invertible D).inverse_apply_eq.mp rfl)⟩
  · rintro ⟨h,e⟩
    rw [((invertible D).inverse_apply_eq.mpr (sub_eq_iff_eq_add.mpr e)),← h,split]

theorem right (x : G) : forward D (backward D x) = x := by
  apply (law D _ _).mpr
  change rest x = rest (rest x + put (mass D (slot none x) + D.cross (rest x))) ∧
    slot none (rest x + put (mass D (slot none x) + D.cross (rest x))) =
      mass D (slot none x) + D.cross (rest (rest x + put (mass D (slot none x) + D.cross (rest x))))
  rw [map_add,restId,restPut,add_zero,map_add,restZero,get,zero_add]
  exact ⟨rfl,rfl⟩

theorem left (x : G) : backward D (forward D x) = x := by
  obtain ⟨h,e⟩ := (law D x _).mp rfl
  change rest (forward D x) + put (mass D (slot none (forward D x)) + D.cross (rest (forward D x))) = x
  rw [h,← e,split]

def jacobian : J := ContinuousLinearEquiv.ofContinuousLinearMap (forward D) (backward D)
  (ContinuousLinearMap.ext (right D)) (ContinuousLinearMap.ext (left D))

/-- Differentiating b = kinetic · (N ψ + shift · d) + offset gives
this law. The cross term includes the derivatives of the coefficients
at the background and the derivative of the offset. -/
theorem differential {b ψ : ℝ → G} {db dψ : G} {t : ℝ}
    (hb : HasDerivAt b db t) (hv : HasDerivAt ψ dψ t)
    (same : ∀ t, rest (ψ t) = rest (b t))
    (linearization : HasDerivAt (fun r => slot none (b r) - mass D (slot none (ψ r)))
      (D.cross (rest db)) t) : jacobian D db = dψ := by
  refine (law D db dψ).mpr ⟨?_,?_⟩
  · have eq := rest.hasFDerivAt.comp_hasDerivAt t hv
    rw [show (rest ∘ ψ) = rest ∘ b from funext same] at eq
    exact eq.unique (rest.hasFDerivAt.comp_hasDerivAt t hb)
  · have e := ((slot none).hasFDerivAt.comp_hasDerivAt t hb).sub
      (((mass D).comp (slot none)).hasFDerivAt.comp_hasDerivAt t hv)
    exact sub_eq_iff_eq_add'.mp (e.unique linearization)

def fields (β : Axis → Op H) (q : Axis → Axis → Op H) : Fields where
  lapse := D.lapse
  shift := β
  q := q
  jac := jacobian D

end Gravity.TorusJacobian
