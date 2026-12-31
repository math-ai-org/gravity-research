module
public import Gravity.TorusIncidence
public import Gravity.SpinRecord
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

noncomputable section
@[expose] public section
namespace Gravity.TorusSamples
open SpinRows SpinChart Filter Set
open scoped Topology ComplexInnerProductSpace ComplexConjugate ContDiff

open TorusModes TorusScheme SpinContinuum SpinMatch
open scoped Real
instance (m : ℕ) : NeZero (rows m) := ⟨(rowPos _).ne'⟩

abbrev Grid (m : ℕ) := Fin 3 → ZMod (rows m)
abbrev Wave := Fin 3 → ℤ
def axis (m : ℕ) (i : Fin 3) : Grid m := Pi.single i 1
def steps (m : ℕ) : Steps (Grid m) := fun i => Equiv.addRight (axis m i)

variable {m : ℕ}
def phase (m : ℕ) (k : Wave) : AddChar (Grid m) ℂ where
  toFun x := ZMod.stdAddChar (∑ i, (k i : ZMod (rows m)) * x i)
  map_zero_eq_one' := by simp
  map_add_eq_mul' x y := by simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib,
    AddChar.map_add_eq_mul]

theorem evaluate (k : Wave) (x : Grid m) :
    phase m k x = ZMod.stdAddChar (∑ i, (k i : ZMod (rows m)) * x i) := rfl

theorem single (k : Wave) (i : Fin 3) :
    phase m k (axis m i) = ZMod.stdAddChar (k i : ZMod (rows m)) := by
  simp [evaluate,axis,Pi.single_apply,mul_ite]

theorem frequencyBound (j : low m) (i : Fin 3) : |j.val.1 i| ≤ 2 * (m:ℤ) := by
  have a := (PiLp.norm_apply_le (wave j.val) i).trans (le_of_lt j.property)
  change ‖(j.val.1 i : ℝ)‖ ≤ 2 * (m:ℝ) at a
  rw [Real.norm_eq_abs] at a
  exact_mod_cast a

theorem separates (j k : low m) (h : phase m (j.val.1 - k.val.1) = 1) :
    j.val.1 = k.val.1 := by
  funext i
  have e := single (m := m) (j.val.1 - k.val.1) i
  rw [h,one_apply,Pi.sub_apply,Int.cast_sub] at e
  have b := ZMod.injective_stdAddChar (e.symm.trans
    (ZMod.stdAddChar.map_zero_eq_one).symm)
  have d := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp (sub_eq_zero.mp b)
  have x := abs_le.mp (frequencyBound j i)
  have y := abs_le.mp (frequencyBound k i)
  unfold rows at d
  have z := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs d (by omega)
  omega

theorem difference (j k : low m) :
    (∑ x, phase m j.val.1 x * conj (phase m k.val.1 x)) =
      if j.val.1 = k.val.1 then (Fintype.card (Grid m) : ℂ) else 0 := by
  have e (x : Grid m) : phase m j.val.1 x * conj (phase m k.val.1 x) =
      phase m (j.val.1 - k.val.1) x := by
    simp only [evaluate,Pi.sub_apply,Int.cast_sub,sub_mul,Finset.sum_sub_distrib]
    rw [sub_eq_add_neg,AddChar.map_add_eq_mul,AddChar.map_neg_eq_conj]
  simp only [e]
  by_cases h : j.val.1 = k.val.1
  · simp [h,evaluate]
  rw [ite_eq_right h]
  exact AddChar.sum_eq_zero_of_ne_one fun r => h (separates j k r)

theorem imag (j k : low m) :
    (∑ x, phase m j.val.1 x * phase m k.val.1 x).im = 0 := by
  have a : (∑ x, phase m j.val.1 x * phase m k.val.1 x) = ∑ x,
      phase m (j.val.1 + k.val.1) x := by
    simp only [evaluate,Pi.add_apply,Int.cast_add,add_mul,Finset.sum_add_distrib,
      AddChar.map_add_eq_mul]
  rw [a]
  by_cases h : phase m (j.val.1 + k.val.1) = 1
  · rw [AddChar.sum_eq_card_of_eq_one h,Complex.natCast_im]
  rw [AddChar.sum_eq_zero_of_ne_one h,Complex.zero_im]

def sample (j : low m) (x : Grid m) :=
  ((phase m j.val.1 x).re - (phase m j.val.1 x).im) / Real.sqrt (Fintype.card (Grid m))

theorem dot (j k : low m) :
    sample j ⬝ᵥ sample k = if j.val.1 = k.val.1 then 1 else 0 := by
  have p : 0 < (Fintype.card (Grid m) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have e (z w : ℂ) : (z.re-z.im) * (w.re-w.im) =
      (z * conj w).re - (z*w).im := by
    simp [Complex.mul_re,Complex.mul_im];ring
  simp only [dotProduct,sample,div_mul_div_comm,Real.mul_self_sqrt p.le,e,← Finset.sum_div,
    Finset.sum_sub_distrib,← Complex.re_sum,← Complex.im_sum,difference,imag,sub_zero]
  split
  · rw [Complex.natCast_re,div_self p.ne']
  rw [Complex.zero_re,zero_div]

end Gravity.TorusSamples
