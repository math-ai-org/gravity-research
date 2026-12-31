module
public import Gravity.TorusParseval
public import Gravity.HarmonicDensity

/-! The covector map is the dual of the inverse frame map. Fourier
representatives are equal almost everywhere, including under addition. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusFrame
open HarmonicDensity TorusModes TorusParseval MeasureTheory UnitAddTorus

abbrev Components := Fin 11 → ℝ

structure Frame where
  forward : Components →ₗ[ℝ] Value
  back : Value →ₗ[ℝ] Components
  symmetric : ∀ x, Sym (forward x)
  left : ∀ x, back (forward x) = x

def linear (p : Components) : Components →ₗ[ℝ] ℝ where
  toFun u := ∑ i, p i * u i
  map_add' u v := by simp [mul_add,Finset.sum_add_distrib]
  map_smul' a u := by simp [mul_left_comm,Finset.mul_sum]

def covector (e : Frame) (p : Components) := represent ((linear p).comp e.back)

theorem dual (e : Frame) (p u : Components) :
    HarmonicSymbol.dual (covector e p) (e.forward u).1 (e.forward u).2 = ∑ i, p i * u i := by
  rw [covector,duality _ (e.symmetric u),LinearMap.comp_apply,e.left]
  rfl

theorem add (e : Frame) (p u : Components) :
    covector e (p+u) = covector e p + covector e u := by
  have h (x : Value) : linear (p+u) (e.back x) = linear p (e.back x) + linear u (e.back x) := by
    simp [linear,add_mul,Finset.sum_add_distrib]
  apply Prod.ext
  · funext i j
    simp only [covector,represent,Prod.fst_add,Pi.add_apply,HarmonicDensity.coefficient,LinearMap.comp_apply,h]
    ring
  · exact h _

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

theorem sum (s : ℕ) (p u : H) (i : Fin 11) :
    synth s (p+u) i = synth s p i + synth s u i := by
  apply mFourierBasis.repr.injective
  rw [map_add]
  refine lp.ext (funext fun k => ?_)
  change mFourierBasis.repr (synth s (p+u) i) k =
    mFourierBasis.repr (synth s p i) k + mFourierBasis.repr (synth s u i) k
  rw [coeff,coeff,coeff,map_add]
  apply Complex.ext <;> simp [TorusParseval.coefficient] <;> ring

def read (s : ℕ) (p : H) (x : Torus) : Components := fun i => realField s p i x

theorem readAdd (s : ℕ) (p u : H) :
    ∀ᵐ x ∂volume48, read s (p+u) x = read s p x + read s u x := by
  have h (i : Fin 11) : ∀ᵐ x ∂volume48, realField s (p+u) i x =
      realField s p i x + realField s u i x := by
    unfold realField
    rw [sum]
    filter_upwards [Lp.coeFn_add (synth s p i) (synth s u i)] with x hx
    exact congrArg Complex.re hx
  filter_upwards [ae_all_iff.mpr h] with x hx
  exact funext hx

def tangent (e : Torus → Frame) (s : ℕ) (u : H) (x : Torus) :=
  (e x).forward (read s u x)

def cotangent (e : Torus → Frame) (s : ℕ) (p : H) (x : Torus) :=
  covector (e x) (read s p x)

theorem cotangentAdd (e : Torus → Frame) (s : ℕ) (p u : H) :
    cotangent e s (p+u) =ᵐ[volume48] cotangent e s p + cotangent e s u := by
  filter_upwards [readAdd s p u] with x h
  rw [cotangent,h,add]
  rfl

theorem pair (e : Torus → Frame) (s : ℕ) (p u : H) :
    let f := fun x => HarmonicSymbol.dual (cotangent e s p x)
      (tangent e s u x).1 (tangent e s u x).2
    Integrable f volume48 ∧ TorusModes.pair s p u = ∫ x, f x ∂volume48 := by
  have h := TorusParseval.work s p u
  simpa only [cotangent,tangent,dual,read] using h

end Gravity.TorusFrame
