module
public import Gravity.TorusFlux
public import Gravity.TorusJacobian

/-! A common characteristic cone determines the first-order system on
gradient fields. We keep the antisymmetric spatial part of the
Lagrangian Hessian until the cancellation of mixed derivatives. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusPrincipal
open TorusModes TorusGraph TorusWave TorusJacobian SpatialEnergy

/-- Kinetic, mixed, and spatial blocks of a quadratic derivative form.
The two mixed blocks have opposite index order. -/
structure Blocks where
  D : TorusJacobian.Data
  shift : Axis → Op H
  q : Axis → Axis → Op H
  timeSpace : Axis → Op H
  spaceTime : Axis → Op H
  spatial : Axis → Axis → Op H

variable (B : Blocks)

def wave := fields B.D B.shift B.q

def drag : TorusFlux.Row := ∑ i, (B.shift i).comp (slot (d i))

def speed : TorusFlux.Row := B.D.lapse.comp ((slot none).comp (forward B.D)) + drag B

def flux (i : Axis) : TorusFlux.Row :=
  (B.spaceTime i).comp (speed B) + ∑ j, (B.spatial i j).comp (slot (d j))

def normalSum (z : Axis → G) : G := ∑ i, normal (wave B) i (forward B.D (z i))

theorem dragValue (x : G) : drag B x = ∑ i, B.shift i (x (d i)) := by
  rw [drag,FunLike.coe_sum,Finset.sum_apply]
  rfl

theorem speedValue (x : G) :
    speed B x = B.D.lapse (forward B.D x none) + drag B x := rfl

theorem fluxValue (i : Axis) (x : G) :
    flux B i x = B.spaceTime i (speed B x) + ∑ j, B.spatial i j (x (d j)) := by
  change B.spaceTime i (speed B x) + (∑ j, (B.spatial i j).comp (slot (d j))) x = _
  rw [FunLike.coe_sum,Finset.sum_apply]
  rfl

theorem restSlot (x : G) (a : Option Axis) : rest x (some a) = x (some a) := by
  change x (some a) - (0:H) = _
  rw [sub_zero]

theorem forwardSlot (x : G) (a : Option Axis) : forward B.D x (some a) = x (some a) := by
  have r := ((law B.D x _).mp rfl).1
  rw [← restSlot,r,restSlot]

theorem normalPosition (z : Axis → G) : normalSum B z (some none) = 0 := by
  change slot (some none) (∑ i, normal (wave B) i (forward B.D (z i))) = _
  rw [map_sum]
  exact Finset.sum_eq_zero fun _ _ => rfl

theorem normalGrad {h : Phase} {z : Axis → G} (hd : TorusLinear.Gradients h z) (j : Axis) :
    normalSum B z (d j) = speed B (z j) := by
  change slot (d j) (∑ i, normal (wave B) i (forward B.D (z i))) = _
  rw [map_sum]
  change ∑ i, (B.shift i (forward B.D (z i) (some (some j))) +
    (if j = i then B.D.lapse.comp (slot none) else 0) (forward B.D (z i))) = _
  rw [Finset.sum_add_distrib,Finset.sum_eq_single j (f := fun i =>
    (if j = i then B.D.lapse.comp (slot none) else 0) (forward B.D (z i)))]
  · rw [ite_eq_left rfl,speedValue,add_comm,dragValue]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [forwardSlot]
    exact congrArg (B.shift i) (TorusFlux.mixed hd i j)
  · intro i _ ne; simp [Ne.symm ne]
  · simp

theorem normalVelocity (z : Axis → G) :
    normalSum B z none = ∑ i, (B.shift i (forward B.D (z i) none) +
      B.D.lapse (∑ j, B.q i j (z i (d j)))) := by
  change slot none (∑ i, normal (wave B) i (forward B.D (z i))) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change B.shift i (forward B.D (z i) none) + B.D.lapse (raise (wave B) i (forward B.D (z i))) = _
  rw [raiseValue]
  simp only [wave,fields,d,forwardSlot]

theorem transformed (z : Axis → G) :
    ∑ i, principal (wave B) i (z i) = backward B.D (normalSum B z) := by
  rw [normalSum,map_sum]
  rfl

theorem backwardSlot (x : G) (a : Option Axis) : backward B.D x (some a) = x (some a) := by
  change rest x (some a) + (0:H) = _
  rw [restSlot,add_zero]

def acoustic (i j : Axis) : Op H :=
  B.D.kinetic.comp ((B.shift i).comp (B.shift j) -
    B.D.lapse.comp (B.D.lapse.comp (B.q i j)))

/-- The mixed and spatial polarizations of the wave symbol. Only the
symmetric part in the two spatial derivative indices is prescribed. -/
structure Cone : Prop where
  commute : ∀ i v, B.D.lapse (B.shift i v) = B.shift i (B.D.lapse v)
  cross : ∀ x : G, x none = 0 → x (some none) = 0 →
    B.D.cross x = ∑ i, (B.D.kinetic (B.shift i (x (d i))) + B.timeSpace i (x (d i)))
  mixed : ∀ i v, B.spaceTime i v + B.timeSpace i v =
    -(B.D.kinetic (B.shift i v) + B.D.kinetic (B.shift i v))
  space : ∀ i j u, B.spatial i j u + B.spatial j i u =
    acoustic B i j u + acoustic B j i u

theorem cancel (p : Cone B) {h : Phase} {z : Axis → G} (hd : TorusLinear.Gradients h z) :
    ∑ i, ∑ j, B.spatial i j (z i (d j)) = ∑ i, ∑ j, acoustic B i j (z i (d j)) := by
  have flip (L : Axis → Axis → Op H) :
      ∑ i, ∑ j, L j i (z i (d j)) = ∑ i, ∑ j, L i j (z i (d j)) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      congrArg (L i j) (TorusFlux.mixed hd j i)
  have e := Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ =>
    Finset.sum_congr (s₁ := Finset.univ) rfl fun j _ => p.space i j (z i (d j))
  simp only [Finset.sum_add_distrib] at e
  rw [flip B.spatial,flip (acoustic B)] at e
  exact (smul_right_injective H (by norm_num : (2:ℝ) ≠ 0)) (by simp only [two_smul]; exact e)

theorem acousticRow (i : Axis) (x : G) :
    ∑ j, acoustic B i j (x (d j)) =
      B.D.kinetic (B.shift i (drag B x) -
        B.D.lapse (B.D.lapse (∑ j, B.q i j (x (d j))))) := by
  rw [dragValue]
  simp only [map_sum,map_sub]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← map_sub]
  rfl

theorem row (p : Cone B) (i : Axis) (x : G) :
    B.D.kinetic (B.D.lapse (B.shift i (forward B.D x none) +
        B.D.lapse (∑ j, B.q i j (x (d j))))) +
      (B.D.kinetic (B.shift i (speed B x)) + B.timeSpace i (speed B x)) =
      -(B.spaceTime i (speed B x) + ∑ j, acoustic B i j (x (d j))) := by
  have e := p.mixed i (speed B x)
  rw [acousticRow, map_add,p.commute]
  rw [show B.timeSpace i (speed B x) =
       -(B.D.kinetic (B.shift i (speed B x)) + B.D.kinetic (B.shift i (speed B x))) -
       B.spaceTime i (speed B x) from eq_sub_of_add_eq' e]
  simp only [speedValue,map_add,map_sub]
  abel

theorem force (p : Cone B) {h : Phase} {z : Axis → G} (hd : TorusLinear.Gradients h z) :
    backward B.D (normalSum B z) none = -∑ i, flux B i (z i) := by
  let u := normalSum B z
  have mixed : B.D.cross (rest u) =
      ∑ i, (B.D.kinetic (B.shift i (speed B (z i))) + B.timeSpace i (speed B (z i))) := by
    rw [p.cross _ (restZero _) ((restSlot u none).trans (normalPosition B z))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show rest u (d i) = speed B (z i) from
      (restSlot u (some i)).trans (normalGrad B hd i)]
  have e := ((law B.D (backward B.D u) u).mp (right B.D u)).2
  have cross : rest (backward B.D u) = rest u :=
    (((law B.D (backward B.D u) u).mp (right B.D u)).1).symm
  change slot none (backward B.D u) = _
  rw [e,cross,mixed,mass,ContinuousLinearMap.comp_apply]
  change B.D.kinetic (B.D.lapse (normalSum B z none)) + _ = _
  rw [normalVelocity,map_sum,map_sum,← Finset.sum_add_distrib]
  simp only [row B p,fluxValue,Finset.sum_neg_distrib,Finset.sum_add_distrib,cancel B p hd]

theorem principalSum (p : Cone B) {h : Phase} {z : Axis → G} (hd : TorusLinear.Gradients h z) :
    ∑ i, principal (wave B) i (z i) =
      ∑ i, TorusFlux.first ⟨speed B,0,flux B,0,0⟩ i (z i) := by
  let P : TorusFlux.Data := ⟨speed B,0,flux B,0,0⟩
  rw [transformed]
  apply PiLp.ext
  rintro (_|(_|j))
  · rw [force B p hd]
    change _ = slot none (∑ i, TorusFlux.first P i (z i))
    rw [map_sum,← Finset.sum_neg_distrib]
    rfl
  · rw [backwardSlot,normalPosition]
    change _ = slot (some none) (∑ i, TorusFlux.first P i (z i))
    rw [map_sum]
    exact (Finset.sum_eq_zero fun _ _ => rfl).symm
  · rw [backwardSlot]
    have e := TorusFlux.grad P 0 z j
    rw [map_zero,add_zero,map_zero,add_zero] at e
    exact (normalGrad B hd j).trans e.symm

def soften : Op G := blocks fun a => (lower 1).comp (slot a)
def direction (i : Axis) : Op G := blocks fun a => (TorusGradient.gradient i).comp (slot a)

theorem lowerDerivative {h : Phase} {z : Axis → G} (hd : TorusLinear.Gradients h z) (i : Axis) :
    soften (z i) = direction i (lift h) := by
  refine PiLp.ext fun a => lp.ext (funext fun k => ?_)
  change lower 1 (z i a) k = TorusGradient.gradient i (lift h a) k
  rw [lower,applyMul,hd,TorusGradient.coeff,TorusGradient.ratio]
  ring

/-- Changes of Sobolev weights can contribute lower-order terms to the
velocity and flux. A term in the undifferentiated field is also allowed. -/
structure Correction where
  smooth : Axis → Op G
  field : Axis → H →L[ℝ] G

variable (P : TorusFlux.Data) (J : Correction)

def model : TorusFlux.Data := ⟨speed B,0,flux B,0,0⟩

def Matches := ∀ i x, TorusFlux.first P i x =
  TorusFlux.first (model B) i x + (J.smooth i (soften x) + J.field i (x (some none)))

def remainder : Op G :=
  (∑ i, ((J.smooth i).comp (direction i) + (J.field i).comp (slot (d i)))) + TorusFlux.lowerOrder P

theorem transfer (p : Cone B) (matchRows : Matches B P J)
    {h : Phase} {z : Axis → G} (hd : TorusLinear.Gradients h z) :
    (∑ i, TorusFlux.first P i (z i)) + TorusFlux.lowerOrder P (lift h) =
      (∑ i, principal (wave B) i (z i)) + remainder P J (lift h) := by
  unfold Matches at matchRows
  simp only [matchRows,lowerDerivative hd,TorusFlux.position hd,Finset.sum_add_distrib]
  rw [principalSum B p hd,add_assoc]
  apply congrArg (fun a : G => (∑ i, TorusFlux.first (model B) i (z i)) + a)
  unfold remainder
  rw [show ∀ x y : Op G, (x+y) (lift h) = x (lift h) + y (lift h) from fun _ _ => rfl,
    Finset.sum_add_distrib,show ∀ x y : Op G, (x+y) (lift h) = x (lift h) + y (lift h)
      from fun _ _ => rfl,FunLike.coe_sum,FunLike.coe_sum,Finset.sum_apply,Finset.sum_apply]
  rfl

theorem hessian (s : ℕ) (C : TorusLegendre.Coefficients) {y : Phase}
    (hy : y.fst ∈ TorusLegendre.chartRegion s C)
    (p : Cone B) (variation : TorusFlux.Variation s C P y) (matchRows : Matches B P J) :
    TorusLinear.HessianForm s C y (principal (wave B)) (remainder P J) := by
  apply TorusSymbol.hessianForm s C hy
  intro h z hd
  rw [← transfer B P J p matchRows hd]
  exact TorusFlux.slots s C P variation h z hd

end Gravity.TorusPrincipal
