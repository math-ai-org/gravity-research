module
public import Gravity.TorusCoercive

/-! Identify the real Fourier rotation with translation of the field.
The displacement is measured in periods of the normalized torus. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusShift
open TorusModes TorusParseval TorusFrame TorusTranslation TorusMultiplication
open ScalarLocalization MeasureTheory UnitAddTorus
open scoped ComplexConjugate

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

def displacement (w : Patch) : Torus := fun i => (w i : UnitAddCircle)

theorem character (w : Patch) (k : K) (a : Component) :
    mFourier k (displacement w) = phase w (k,a) := by
  simp only [mFourier,ContinuousMap.coe_mk,displacement,AddCircle.fourier_coe_apply,
    ← Complex.exp_sum,phase,SpinWave.scalar,SpinWave.angle,SpinFourier.freq,wave,
    WithLp.ofLp_toLp,Complex.ofReal_sum,Finset.sum_mul]
  apply congrArg Complex.exp
  refine Finset.sum_congr rfl fun i _ => ?_
  push_cast
  ring

theorem translateCharacter (k : K) (z b : Torus) :
    mFourier k (z+b) = mFourier k z * mFourier k b := by
  simp only [mFourier,ContinuousMap.coe_mk,Pi.add_apply,AddCircle.fourier_apply,
    smul_add,AddCircle.toCircle_add,Circle.coe_mul,Finset.prod_mul_distrib]

theorem coeffShift (w : Patch) (p : H) (a : Component) (k : K) :
    coefficient (rotate w p) a k = mFourier k (displacement w) * coefficient p a k := by
  rw [character _ _ a]
  have h : phase w (-k,a) = conj (phase w (k,a)) := reflected w (k,a)
  apply Complex.ext <;>
    simp [coefficient,value,h,TorusGradient.reverse,Complex.mul_re,Complex.mul_im] <;> ring

def shift (b : Torus) : Space →+ Space :=
  Lp.compMeasurePreserving _ (measurePreserving_add_right volume b)

theorem integralShift (b : Torus) (f : Space) (k : K) :
    mFourierBasis.repr (shift b f) k = mFourier k b * mFourierBasis.repr f k := by
  rw [mFourierBasis_repr,mFourierBasis_repr,mFourierCoeff,mFourierCoeff,← integral_const_mul,
    ← integral_add_right_eq_self (fun z => mFourier k b * (mFourier (-k) z • f z)) b]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_compMeasurePreserving f (measurePreserving_add_right volume b)]
    with z h
  have one : mFourier k b * mFourier (-k) b = 1 := by
    rw [← mFourier_add,add_neg_cancel,mFourier_zero]
    rfl
  rw [shift,h,Function.comp_apply,translateCharacter]
  simp only [smul_eq_mul]
  linear_combination -(mFourier (-k) z * f (z+b)) * one

theorem synthesis (w : Patch) (p : H) (a : Component) :
    synth 0 (rotate w p) a = shift (displacement w) (synth 0 p a) := by
  apply mFourierBasis.repr.injective
  refine lp.ext (funext fun k => ?_)
  rw [coeff,integralShift,coeff,TorusSynthesis.lowerZero,TorusSynthesis.lowerZero,coeffShift]

theorem shiftRead (w : Patch) (p : H) :
    ∀ᵐ z ∂volume48, read 0 (rotate w p) z = read 0 p (z + displacement w) := by
  have h (a : Component) : ∀ᵐ z ∂volume48,
      realField 0 (rotate w p) a z = realField 0 p a (z + displacement w) := by
    unfold realField
    rw [synthesis]
    filter_upwards [Lp.coeFn_compMeasurePreserving (synth 0 p a)
      (measurePreserving_add_right volume (displacement w))] with z hz
    exact congrArg Complex.re hz
  filter_upwards [ae_all_iff.mpr h] with z e
  exact funext e

def move (w : Patch) (A : MatrixField) : MatrixField :=
  ⟨fun z => A (z + displacement w),by fun_prop⟩

theorem transport (w : Patch) (A : MatrixField) (p : H) :
    rotate w (operator A p) = operator (move w A) (rotate w p) := by
  apply TorusSynthesis.unique
  filter_upwards [shiftRead w (operator A p),action (move w A) (rotate w p),shiftRead w p,
    (measurePreserving_add_right volume (displacement w)).quasiMeasurePreserving.ae
      (action A p)] with z h a b e
  rw [h,a,b,e]
  rfl


theorem rotateAdd (v w : Patch) (p : H) : rotate v (rotate w p) = rotate (v+w) p := by
  apply TorusSynthesis.unique
  filter_upwards [shiftRead v (rotate w p),shiftRead (v+w) p,
    (measurePreserving_add_right volume (displacement v)).quasiMeasurePreserving.ae
      (shiftRead w p)] with z h a b
  have e : displacement (v+w) = displacement v + displacement w := by
    funext i
    rfl
  rw [h,b,a,e,add_assoc]

theorem rotateZero (p : H) : rotate 0 p = p := by
  apply TorusSynthesis.unique
  filter_upwards [shiftRead 0 p] with z h
  rw [h,show displacement 0 = 0 from rfl,add_zero]

end Gravity.TorusShift
