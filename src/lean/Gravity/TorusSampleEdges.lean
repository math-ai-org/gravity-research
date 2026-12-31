module
public import Gravity.TorusSamples

noncomputable section
@[expose] public section
namespace Gravity.TorusSampleEdges
open SpinRows SpinChart Filter Set
open scoped Topology ComplexInnerProductSpace ComplexConjugate ContDiff

open TorusSamples TorusModes SpinMatch SpinContinuum
open TorusIncidence (angle)
open scoped Real

variable {m : ℕ}

theorem factor (j : low m) (i : Fin 3) :
    2 - phase m j.val.1 (axis m i) - conj (phase m j.val.1 (axis m i)) =
      ↑(4 * Real.sin (angle j i) ^ 2 : ℝ) := by
  rw [single,ZMod.stdAddChar_coe]
  have h : 2 * (Real.pi : ℂ) * Complex.I * (j.val.1 i : ℂ) / rows m =
      ↑(2 * angle j i : ℝ) * Complex.I := by
    rw [angle]
    push_cast
    ring
  rw [h]
  apply Complex.ext
  · simp only [Complex.sub_re,Complex.conj_re,Complex.exp_ofReal_mul_I_re,
      Complex.ofReal_re,Real.cos_two_mul,show (2:ℂ).re = 2 by norm_num]
    nlinarith [Real.sin_sq_add_cos_sq (angle j i)]
  simp only [Complex.sub_im,Complex.conj_im,Complex.ofReal_im,show (2:ℂ).im = 0 by norm_num]
  ring

theorem eigen (j : low m) (i : Fin 3) (x : Grid m) :
    2 * sample j x - sample j (x + axis m i) - sample j (x - axis m i) =
      4 * Real.sin (angle j i)^2 * sample j x := by
  have e : 2 * phase m j.val.1 x - phase m j.val.1 (x + axis m i) -
      phase m j.val.1 (x - axis m i) =
      ↑(4 * Real.sin (angle j i)^2 : ℝ) * phase m j.val.1 x := by
    rw [← factor,sub_eq_add_neg x,AddChar.map_add_eq_mul,AddChar.map_add_eq_mul,
      AddChar.map_neg_eq_conj]; ring
  have r := congrArg Complex.re e
  have b := congrArg Complex.im e
  simp only [Complex.sub_re,Complex.sub_im,Complex.mul_im,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,add_zero,sub_zero,show (2:ℂ).re = 2 by norm_num,show (2:ℂ).im = 0 by norm_num] at r b
  simp only [sample,← mul_div_assoc,← sub_div]
  exact congrArg (· / Real.sqrt (Fintype.card (Grid m))) (by linarith)

def diff (f : Grid m → ℝ) (l : Edge (Grid m)) := f l.2 - f (steps m l.1 l.2)

theorem part (j : low m) (i : Fin 3) (f : Grid m → ℝ) :
    (∑ x : Grid m, diff f (i,x) * diff (sample j) (i,x)) =
      4 * Real.sin (angle j i)^2 * (f ⬝ᵥ sample j) := by
  have a : (∑ x, f (x + axis m i) * (sample j x - sample j (x + axis m i))) =
      ∑ x, f x * (sample j (x - axis m i) - sample j x) :=
    Fintype.sum_equiv (Equiv.addRight (axis m i)) _ _ fun x => by simp
  simp only [diff,steps,Equiv.coe_addRight,sub_mul,Finset.sum_sub_distrib]
  rw [a,← Finset.sum_sub_distrib,dotProduct,Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  linear_combination f x * eigen j i x

theorem gradient (j : low m) (f : Grid m → ℝ) :
    diff f ⬝ᵥ diff (sample j) = 4 * TorusIncidence.spectrum j * (f ⬝ᵥ sample j) := by
  rw [dotProduct,Fintype.sum_prod_type]
  simp only [part,← Finset.sum_mul,← Finset.mul_sum,TorusIncidence.spectrum]

def unit (j : low m) (l : Edge (Grid m)) :=
  ((rows m : ℝ) / 48 / TorusIncidence.frequency j) * diff (sample j) l

theorem same {j k : low m} (h : j.val.1 = k.val.1) : sample j = sample k := by
  funext x
  simp only [sample,h]

theorem dot (j k : low m) (h : j.val.1 ≠ 0) :
    unit j ⬝ᵥ unit k = if j.val.1 = k.val.1 then 1 else 0 := by
  have e (u v : ℝ) (x y : Edge (Grid m) → ℝ) :
      (fun l => u * x l) ⬝ᵥ (fun l => v * y l) = u*v * (x ⬝ᵥ y) := by
    simp only [dotProduct,Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  unfold unit
  rw [e,gradient,TorusSamples.dot]
  split
  next hk =>
    have eq : TorusIncidence.frequency j = TorusIncidence.frequency k := by
      simp only [TorusIncidence.frequency,TorusIncidence.spectrum,angle,hk]
    have p := (TorusIncidence.bounds j h).1
    have b : 0 < TorusIncidence.frequency j := lt_of_lt_of_le (by norm_num) p
    rw [← eq,← sq]
    field_simp
    rw [TorusIncidence.frequency]
    have s : 0 ≤ TorusIncidence.spectrum j := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [show TorusIncidence.spectrum k = TorusIncidence.spectrum j by simp only [TorusIncidence.spectrum,angle,hk],mul_pow,Real.sq_sqrt s]
    ring
  simp

end Gravity.TorusSampleEdges
