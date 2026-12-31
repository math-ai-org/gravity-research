module
public import Gravity.TorusModes
public import Mathlib.Analysis.Fourier.AddCircleMulti

/-! Fourier synthesis on the normalized torus t = x/48. The real
basis cos(2π k·t) − sin(2π k·t) is orthonormal, including k = 0.
It is a fixed rotation of the two real modes at k and -k. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusParseval
open MeasureTheory UnitAddTorus TorusModes
open scoped RealInnerProductSpace ComplexConjugate

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

abbrev Torus := UnitAddTorus (Fin 3)
abbrev K := Fin 3 → ℤ
abbrev Component := Fin 11
def volume48 : Measure Torus := volume
abbrev Space := Lp ℂ 2 (volume : Measure Torus)
abbrev Field := Component → Torus → ℝ

def coefficient (p : H) (a : Component) (k : K) : ℂ :=
  ⟨(p (k,a) + p (-k,a))/2,(p (k,a) - p (-k,a))/2⟩

def Expansion (s : ℕ) (p : H) (f : Field) :=
  ∀ a, ∃ F : Space, (∀ᵐ t, F t = (f a t : ℂ)) ∧
    ∀ k, mFourierBasis.repr F k = coefficient (lower s p) a k

theorem reflect (p : H) (a : Component) (k : K) :
    coefficient p a (-k) = conj (coefficient p a k) := by
  apply Complex.ext <;> simp [coefficient] <;> ring

theorem pair (p u : H) (a : Component) (k : K) :
    (inner ℂ (coefficient p a k) (coefficient u a k)).re =
      (p (k,a)*u (k,a) + p (-k,a)*u (-k,a))/2 := by
  simp only [RCLike.inner_apply,Complex.mul_re,Complex.conj_re,Complex.conj_im,coefficient]
  ring

theorem integralPair {f g : Torus → ℝ} {F Y : Space}
    (ef : ∀ᵐ t, F t = (f t : ℂ)) (eg : ∀ᵐ t, Y t = (g t : ℂ)) :
    Integrable (fun t => f t * g t) ∧ (inner ℂ F Y).re = ∫ t, f t * g t := by
  have a := L2.integrable_inner (𝕜 := ℂ) F Y
  have eq : (fun t => (inner ℂ (F t) (Y t)).re) =ᵐ[volume] fun t => f t * g t := by
    filter_upwards [ef,eg] with t hf hg
    simp [hf,hg,RCLike.inner_apply,mul_comm]
  refine ⟨a.re.congr eq,?_⟩
  rw [L2.inner_def]
  exact (integral_re a).symm.trans (integral_congr_ae eq)

theorem component {p u : H} {a : Component} {F Y : Space}
    (ef : ∀ k, mFourierBasis.repr F k = coefficient p a k)
    (eg : ∀ k, mFourierBasis.repr Y k = coefficient u a k) :
    HasSum (fun k => p (k,a) * u (k,a)) (inner ℂ F Y).re := by
  have su : Summable (fun k : K => p (k,a)*u (k,a)) := by
    have h := (lp.summable_inner (𝕜 := ℝ) p u).comp_injective
      (show Function.Injective (fun k : K => (k,a)) by intro i j e; exact congrArg Prod.fst e)
    simpa only [Real.inner_apply,Function.comp_def] using h
  have h := RCLike.hasSum_re ℂ (lp.hasSum_inner (𝕜 := ℂ)
    (mFourierBasis.repr F) (mFourierBasis.repr Y))
  rw [mFourierBasis.repr.inner_map_map] at h
  have h' : HasSum (fun k : K => (p (k,a)*u (k,a) + p (-k,a)*u (-k,a))/2)
      (inner ℂ F Y).re := by
    refine h.congr_fun fun k => ?_
    rw [ef,eg]
    exact (pair _ _ _ _).symm
  have t := su.hasSum
  have e := h'.unique ((t.add ((Equiv.neg K).hasSum_iff.mpr t)).div_const 2)
  rw [show ∀ s : ℝ, (s+s)/2=s by intro s; ring] at e
  exact e.symm ▸ t

theorem weighted (s : ℕ) (p u : H) :
    TorusModes.pair s p u = ⟪lower s p,lower s u⟫ := by
  change ⟪lower (2*s) p,u⟫ = _
  rw [lp.inner_eq_tsum,lp.inner_eq_tsum]
  refine tsum_congr fun j => ?_
  simp only [lower,applyMul,Real.inner_apply,factor,pow_mul',← inv_pow]
  ring

theorem parseval {s : ℕ} {p u : H} {f g : Field} (a : Expansion s p f) (b : Expansion s u g) :
    Integrable (fun t => ∑ j, f j t * g j t) ∧
    TorusModes.pair s p u = ∫ t, ∑ j, f j t * g j t := by
  choose F hf ef using a
  choose Y hg eg using b
  have h (j : Component) := integralPair (hf j) (hg j)
  have lim : HasSum (fun k : K => ∑ j, lower s p (k,j) * lower s u (k,j))
      (TorusModes.pair s p u) := by
    rw [weighted]
    exact (lp.hasSum_inner (𝕜 := ℝ) (lower s p) (lower s u)).prod_fiberwise
      (fun k => by simpa only [Real.inner_apply] using
        hasSum_fintype (fun j => lower s p (k,j)*lower s u (k,j)))
  have c (j : Component) : HasSum (fun k : K => lower s p (k,j) * lower s u (k,j))
      (∫ t, f j t * g j t) := by
    rw [← (h j).2]
    exact component (ef j) (eg j)
  refine ⟨integrable_finsetSum _ (fun i _ => (h i).1),?_⟩
  rw [integral_finsetSum _ (fun i _ => (h i).1)]
  exact lim.unique (hasSum_sum fun i _ => c i)


theorem summable (p : H) (a : Component) : Memℓp (coefficient p a) 2 := by
  apply memℓp_gen
  have h := (lp.summable_inner (𝕜 := ℝ) p p).comp_injective
    (show Function.Injective (fun k : K => (k,a)) by intro i j e; exact congrArg Prod.fst e)
  have h' : Summable (fun k : K => p (k,a)*p (k,a)) := by
    simpa only [Real.inner_apply,Function.comp_def] using h
  refine ((h'.add ((Equiv.neg K).summable_iff.mpr h')).div_const 2).congr fun k => ?_
  have e := pair p p a k
  rw [inner_self_eq_norm_sq_to_K] at e
  simpa [← Complex.ofReal_pow] using e.symm

def synth (s : ℕ) (u : H) (a : Component) : Space :=
  mFourierBasis.repr.symm ⟨coefficient (lower s u) a,summable _ _⟩

def realField (s : ℕ) (u : H) (a : Component) (t : Torus) := (synth s u a t).re

theorem coeff (s : ℕ) (u : H) (a : Component) (k : K) :
    mFourierBasis.repr (synth s u a) k = coefficient (lower s u) a k := by
  rw [synth,mFourierBasis.repr.apply_symm_apply]
  rfl

theorem conjugate (Y : Space) (k : K) :
    mFourierBasis.repr (Complex.conjCLE.toContinuousLinearMap.compLp Y) k =
      conj (mFourierBasis.repr Y (-k)) := by
  rw [mFourierBasis_repr,mFourierBasis_repr,mFourierCoeff,mFourierCoeff,← integral_conj]
  apply integral_congr_ae
  filter_upwards [Complex.conjCLE.toContinuousLinearMap.coeFn_compLp Y] with t h
  simp only [h,smul_eq_mul,map_mul,neg_neg,mFourier_neg]
  rfl

theorem expansion (s : ℕ) (u : H) : Expansion s u (realField s u) := by
  intro a
  let f := synth s u a
  have e : Complex.conjCLE.toContinuousLinearMap.compLp f = f := by
    apply mFourierBasis.repr.injective
    refine lp.ext (funext fun k => ?_)
    rw [conjugate]
    simp only [f,coeff,reflect,starRingEnd_self_apply]
  refine ⟨f,?_,coeff s u a⟩
  filter_upwards [Complex.conjCLE.toContinuousLinearMap.coeFn_compLp f] with t h
  rw [e] at h
  exact (Complex.conj_eq_iff_re.mp h.symm).symm

theorem work (s : ℕ) (p u : H) :
    Integrable (fun t => ∑ a, realField s p a t * realField s u a t) volume48 ∧
    TorusModes.pair s p u =
      ∫ t, ∑ a, realField s p a t * realField s u a t ∂volume48 :=
  parseval (expansion s p) (expansion s u)
end Gravity.TorusParseval
