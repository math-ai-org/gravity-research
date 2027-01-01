module
public import Gravity.ClockFourierTest
public import Gravity.ClockCutoff

/-! The normalized real probes as vectors in the Sobolev coefficient
spaces. The formula also covers the zero frequency. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockSource
open TorusModes TorusParseval TorusFrame TorusContinuous UnitAddTorus
open ClockProbe (probe)
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff ComplexConjugate
variable {s n : ℕ} {T : Slab} {t : ℝ}

def mode (s : ℕ) (k : K) : H := lp.single 2 (k,0) (factor s (k,0) / factor 6 (k,0))

theorem size (k : K) : ‖mode 4 k‖ = ClockCutoff.ratio k := by
  unfold mode ClockCutoff.ratio
  rw [lp.norm_single (by norm_num),Real.norm_of_nonneg
    (div_nonneg (pos _ _).le (pos _ _).le)]

theorem down (s : ℕ) (k : K) : lower s (mode s k) = mode 0 k := by
  refine lp.ext (funext fun j => ?_)
  rw [lower,applyMul,mode,mode]
  by_cases e : j = (k,0)
  · rw [e,lp.single_apply_self,lp.single_apply_self,
      show factor 0 (k,0) = 1 from pow_zero _]
    have := pos s (k,0)
    field_simp
  rw [lp.single_apply_ne _ _ _ e,lp.single_apply_ne _ _ _ e,mul_zero]

theorem decomposition (k : K) (a : Component) :
    seriesAt 6 (mode 6 k) a =
    let c := if a = 0 then (factor 6 (k,0))⁻¹ else 0
    (⟨c/2,c/2⟩ : ℂ) • mFourier k + (⟨c/2,-(c/2)⟩ : ℂ) • mFourier (-k) := by
  let c := if a = 0 then (factor 6 (k,0))⁻¹ else 0
  let z : ℂ := ⟨c/2,c/2⟩
  have get (l : K) : mode 0 k (l,a) = if l = k then c else 0 := by
    by_cases h : l = k <;> simp [mode,lp.single_apply,Pi.single_apply,c,h,
      show factor 0 (k,0) = 1 from pow_zero _]
  have eq (l : K) : coefficient (lower 6 (mode 6 k)) a l =
      (if l = k then z else 0) + (if l = -k then conj z else 0) := by
    simp only [down,coefficient,get,neg_eq_iff_eq_neg]
    split_ifs <;> apply Complex.ext <;> simp [z]
    ring
  have h := (hasSum_ite_eq k (z • mFourier k)).add
    (hasSum_ite_eq (-k) (conj z • mFourier (-k)))
  refine (TorusContinuous.expansion (by decide : 3 ≤ 6) (mode 6 k) a).unique ?_
  refine h.congr_fun fun l => ?_
  rw [eq]
  apply ContinuousMap.ext
  intro w
  simp only [smul_apply,smul_eq_mul,add_mul,add_apply]
  congr 1
  · split <;> simp [*, smul_eq_mul]
  · split <;> simp [*, smul_eq_mul]

theorem profile (k : K) (z : Torus) (a : Component) :
    field 6 (mode 6 k) z a = if a = 0 then probe k z else 0 := by
  change (seriesAt 6 (mode 6 k) a z).re = _
  rw [decomposition]
  simp only [add_apply,smul_apply,smul_eq_mul,mFourier_neg,
    Complex.add_re,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  by_cases e : a = 0 <;> simp [e,probe,TorusCharacters.real,TorusCharacters.imag]
  ring

theorem realized (s : ℕ) (k : K) :
    ∀ᵐ z ∂volume48, ∀ a, read 0 (lower s (mode s k)) z a = if a = 0 then probe k z else 0 := by
  rw [down,← down 6 k,TorusProduct.readLower,zero_add]
  filter_upwards [TorusContinuous.represents (by decide : 3 ≤ 6) (mode 6 k)] with z hz
  rw [← hz]
  exact profile k z
end Gravity.ClockSource
