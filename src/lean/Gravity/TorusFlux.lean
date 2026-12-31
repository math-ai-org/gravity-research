module
public import Gravity.TorusSymbol
public import Gravity.TorusWave

/-! First-order form from the velocity and the two terms of the weak
position variation. Only one derivative of the flux enters the force. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusFlux
open TorusModes TorusLegendre TorusGraph TorusSymbol TorusWave SpatialEnergy
open TorusGradient
open scoped RealInnerProductSpace

abbrev Row := G →L[ℝ] H

def Derivative (i : Axis) (x dx : H) :=
  ∀ j, dx j = component i j * x (reverse j)

theorem parts (s : ℕ) {i : Axis} {x dx : H} (h : Derivative i x dx) (u : H) :
    pair s x (gradient i u) = -pair s dx (lower 1 u) := by
  have e : gradient i (lower (2*s) x) = lower 1 (lower (2*s) dx) := by
    refine lp.ext (funext fun j => ?_)
    rw [coeff,lower,lower,applyMul,applyMul,applyMul,h,TorusGradient.ratio,
      show factor (2*s) (reverse j) = factor (2*s) j by simp [factor,weight,frequency,reflect]]
    ring
  have a (v : H) : ⟪lower 1 v,u⟫ = ⟪v,lower 1 u⟫ := by
    rw [lp.inner_eq_tsum,lp.inner_eq_tsum]
    refine tsum_congr fun j => ?_
    simp only [Real.inner_apply,lower,applyMul]
    ring
  change ⟪lower (2*s) x,gradient i u⟫ = -⟪lower (2*s) dx,lower 1 u⟫
  rw [← neg_neg ⟪_,gradient i u⟫,← TorusGradient.skew,e,a]

structure Data where
  velocity : Row
  source : Row
  flux : Axis → Row
  dv : Axis → Row
  df : Axis → Row

variable (s : ℕ) (C : Coefficients) (P : Data) {y : Phase}

def Commutator (i : Axis) (a b : Row) :=
  ∀ h d, TorusLinear.Gradients h d →
    Derivative i (a (lift h)) (a (d i) + b (lift h))

structure Variation (y : Phase) : Prop where
  speed : ∀ h, P.velocity (lift h) = change C y h
  weak : ∀ h u, positionVariation s C y h u =
    pair s (P.source (lift h)) (lower 1 u) +
      ∑ i, pair s (P.flux i (lift h)) (gradient i u)
  velocityDerivative : ∀ i, Commutator i P.velocity (P.dv i)
  fluxDerivative : ∀ i, Commutator i (P.flux i) (P.df i)

def first (i : Axis) : Op G := blocks fun a => match a with
  | none => -P.flux i
  | some none => 0
  | some (some j) => if j = i then P.velocity else 0

def lowerOrder : Op G := blocks fun a => match a with
  | none => P.source - ∑ i, P.df i
  | some none => P.velocity
  | some (some j) => P.dv j

theorem force (x : G) (d : Axis → G) :
    ((∑ i, first P i (d i)) + lowerOrder P x) none =
      P.source x - ∑ i, (P.flux i (d i) + P.df i x) := by
  change slot none ((∑ i, first P i (d i)) + lowerOrder P x) = _
  rw [map_add,map_sum]
  change ∑ i, -(P.flux i (d i)) + (P.source x - (∑ i, P.df i) x) = _
  rw [FunLike.coe_sum,Finset.sum_apply,Finset.sum_add_distrib,Finset.sum_neg_distrib]
  abel

theorem value (x : G) (d : Axis → G) :
    ((∑ i, first P i (d i)) + lowerOrder P x) (some none) = P.velocity x := by
  change slot (some none) ((∑ i, first P i (d i)) + lowerOrder P x) = _
  rw [map_add,map_sum]
  change (∑ _ : Axis, (0:H)) + P.velocity x = _
  simp

theorem grad (x : G) (d : Axis → G) (j : Axis) :
    ((∑ i, first P i (d i)) + lowerOrder P x) (some (some j)) = P.velocity (d j) + P.dv j x := by
  change slot (TorusWave.d j) ((∑ i, first P i (d i)) + lowerOrder P x) = _
  rw [map_add,map_sum]
  change (∑ i, (if j = i then P.velocity else (0:Row)) (d i)) + P.dv j x = _
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ ne
    simp [Ne.symm ne]
  · simp

theorem slots (p : Variation s C P y) (h : Phase) (d : Axis → G) (hd : TorusLinear.Gradients h d) :
    Slots s C y h ((∑ i, first P i (d i)) + lowerOrder P (lift h)) := by
  refine ⟨(value P _ _).trans (p.speed h),fun i j => ?_,fun u => ?_⟩
  · rw [grad,← p.speed]
    exact p.velocityDerivative i h d hd j
  · rw [force,p.weak,map_sub,map_sum,show ∀ f g : H →L[ℝ] ℝ, (f-g) (lower 1 u) =
      f (lower 1 u) - g (lower 1 u) from fun _ _ => rfl,FunLike.coe_sum,Finset.sum_apply]
    have e (i : Axis) := parts s (p.fluxDerivative i h d hd) u
    simp only [e,Finset.sum_neg_distrib,sub_eq_add_neg]

theorem form (hy : y.fst ∈ chartRegion s C) (p : Variation s C P y) :
    TorusLinear.HessianForm s C y (first P) (lowerOrder P) :=
  TorusSymbol.hessianForm s C hy (slots s C P p)

theorem mixed {h : Phase} {z : Axis → G} (hd : TorusLinear.Gradients h z) (i j : Axis) :
    z i (TorusWave.d j) = z j (TorusWave.d i) := by
  refine lp.ext (funext fun k => ?_)
  rw [hd,hd]
  change component i k * gradient j h.fst (reverse k) =
    component j k * gradient i h.fst (reverse k)
  rw [coeff,coeff,opposite,opposite,TorusGradient.ratio,TorusGradient.ratio]
  ring

theorem position {h : Phase} {z : Axis → G} (hd : TorusLinear.Gradients h z) (i : Axis) :
    z i (some none) = lift h (TorusWave.d i) := by
  refine lp.ext (funext fun k => ?_)
  rw [hd]
  change component i k * lower 1 h.fst (reverse k) = gradient i h.fst k
  rw [coeff,TorusGradient.ratio,lower,applyMul,show factor 1 (reverse k) = factor 1 k by
    simp [factor,weight,frequency,reflect]]
  ring

end Gravity.TorusFlux
