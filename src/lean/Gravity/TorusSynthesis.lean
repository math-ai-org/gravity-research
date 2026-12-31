module
public import Gravity.TorusFrame

/-! The real Fourier coordinates at order zero represent every
square-integrable eleven-component field. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusSynthesis
open MeasureTheory UnitAddTorus TorusModes TorusParseval TorusFrame
open scoped RealInnerProductSpace ComplexConjugate

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

theorem lowerZero (p : H) : lower 0 p = p := by
  refine lp.ext (funext fun j => ?_)
  simp [lower,applyMul,factor]

theorem inner (p u : H) :
    Integrable (fun x => ∑ a, read 0 p x a * read 0 u x a) volume48 ∧
    ⟪p,u⟫ = ∫ x, ∑ a, read 0 p x a * read 0 u x a ∂volume48 := by
  have e : TorusModes.pair 0 p u = ⟪p,u⟫ := by
    change ⟪lower (2*0) p,u⟫ = _
    rw [mul_zero,lowerZero]
  exact ⟨(work 0 p u).1,e.symm.trans (work 0 p u).2⟩

theorem unique {p u : H} (h : read 0 p =ᵐ[volume48] read 0 u) : p = u := by
  apply TorusModes.separates 0
  intro v
  rw [(work _ _ _).2,(work _ v u).2]
  apply integral_congr_ae
  filter_upwards [h] with x hx
  change ∑ a, read 0 v x a * read 0 p x a = ∑ a, read 0 v x a * read 0 u x a
  rw [hx]

theorem mem (p : H) (a : Component) : MemLp (fun x => read 0 p x a) 2 volume48 :=
  (Lp.memLp (synth 0 p a)).re

theorem scale (r : ℝ) (p : H) :
    ∀ᵐ x ∂volume48, read 0 (r • p) x = r • read 0 p x := by
  have h (a : Component) : synth 0 (r • p) a = (r:ℂ) • synth 0 p a := by
    apply mFourierBasis.repr.injective
    rw [map_smul]
    refine lp.ext (funext fun k => ?_)
    change mFourierBasis.repr (synth 0 (r • p) a) k =
      (r : ℂ) * mFourierBasis.repr (synth 0 p a) k
    rw [coeff,coeff,lowerZero,lowerZero]
    apply Complex.ext <;> simp [coefficient] <;> ring
  have ha (a : Component) :
      ∀ᵐ x ∂volume48, read 0 (r • p) x a = r * read 0 p x a := by
    change ∀ᵐ x ∂volume48, (synth 0 (r • p) a x).re = r * (synth 0 p a x).re
    rw [h]
    filter_upwards [Lp.coeFn_smul (r:ℂ) (synth 0 p a)] with x hx
    rw [hx,Pi.smul_apply,smul_eq_mul]
    simp
  filter_upwards [ae_all_iff.mpr ha] with x hx
  exact funext hx

def fromComplex (f : Component → Space) (j : Label) :=
  let c := mFourierBasis.repr (f j.2) j.1
  c.re + c.im

theorem squareSum (f : Component → Space) : Memℓp (fromComplex f) 2 := by
  apply memℓp_gen
  apply (Equiv.prodComm Component K).summable_iff.mp
  refine (summable_prod_of_nonneg (fun _ => Real.rpow_nonneg (norm_nonneg _) _)).mpr ⟨fun a => ?_,(hasSum_fintype _).summable⟩
  let v := mFourierBasis.repr (f a)
  have h := ((lp.memℓp v).summable (by norm_num)).mul_left 2
  refine h.of_nonneg_of_le (fun _ => Real.rpow_nonneg (norm_nonneg _) _) fun k => ?_
  change ‖(v k).re + (v k).im‖ ^ (2:ENNReal).toReal ≤ 2 * ‖v k‖ ^ (2:ENNReal).toReal
  norm_num [Real.norm_eq_abs,Complex.sq_norm,Complex.normSq_apply]
  nlinarith [sq_nonneg ((v k).re - (v k).im)]

theorem onto {g : Torus → Components} (h : ∀ a, MemLp (fun x => g x a) 2 volume48) :
    ∃ p : H, read 0 p =ᵐ[volume48] g := by
  let f : Component → Space := fun a => ((h a).ofReal (K := ℂ)).toLp _
  have fg (a : Component) : ∀ᵐ x ∂volume48, f a x = (g x a : ℂ) :=
    ((h a).ofReal (K := ℂ)).coeFn_toLp
  have real (a : Component) : Complex.conjCLE.toContinuousLinearMap.compLp (f a) = f a := by
    apply Lp.ext
    filter_upwards [Complex.conjCLE.toContinuousLinearMap.coeFn_compLp (f a),fg a] with x hx ex
    rw [hx]
    change conj (f a x) = _
    rw [ex,Complex.conj_ofReal]
  let p : H := ⟨fromComplex f,squareSum f⟩
  have synthesis (a : Component) : synth 0 p a = f a := by
    apply mFourierBasis.repr.injective
    refine lp.ext (funext fun k => ?_)
    have e := conjugate (f a) (-k)
    rw [real,neg_neg] at e
    rw [coeff,lowerZero]
    change (⟨(fromComplex f (k,a) + fromComplex f (-k,a))/2,
      (fromComplex f (k,a) - fromComplex f (-k,a))/2⟩ : ℂ) = _
    apply Complex.ext <;> simp [fromComplex,e]
    ring
  refine ⟨p,?_⟩
  filter_upwards [ae_all_iff.mpr fg] with x hx
  funext a
  change (synth 0 p a x).re = _
  rw [synthesis,hx,Complex.ofReal_re]

end Gravity.TorusSynthesis
