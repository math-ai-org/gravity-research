module
public import Gravity.TorusSynthesis
public import Gravity.TorusGradient
public import Mathlib.Analysis.PSeries

/-! Absolute summability of weighted Fourier coefficients on the
three-dimensional torus, by comparison with three one-dimensional
series. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusSummability
open TorusModes TorusParseval TorusGradient
open scoped RealInnerProductSpace

def offset (a : ℤ) := |(a:ℝ) + 1/2|
def profile (a : ℤ) := 1 / (offset a)^2

theorem offsetPos (a : ℤ) : 0 < offset a := by
  apply abs_pos.mpr
  intro h
  have e : 2 * (a:ℝ) + 1 = 0 := by linarith
  have k : 2 * a + 1 = 0 := by exact_mod_cast e
  omega

theorem one : Summable profile := by
  unfold profile
  simpa [offset] using
    (Real.summable_one_div_int_add_rpow (1/2) 2).mpr (by norm_num)

theorem three : Summable (fun k : K => profile (k 0) * (profile (k 1) * profile (k 2))) := by
  have p : 0 ≤ profile := fun i => by change (0:ℝ) ≤ 1 / (offset i)^2; positivity
  have a : Summable (fun u : ℤ × ℤ => profile u.1 * profile u.2) :=
    one.mul_of_nonneg one p p
  have b : Summable (fun u : ℤ × ℤ × ℤ => profile u.1 * (profile u.2.1 * profile u.2.2)) :=
    one.mul_of_nonneg a p (fun u => by change 0 ≤ profile u.1 * profile u.2; exact mul_nonneg (p u.1) (p u.2))
  let f := fun k : K => (k 0,k 1,k 2)
  have inj : Function.Injective f := by
    intro k l h
    simp only [f,Prod.mk.injEq] at h
    funext i
    fin_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2
  simpa only [Function.comp_def,f] using b.comp_injective inj

def constant := 1 + unit⁻¹

theorem upper (j : Label) (i : Fin 3) : offset (j.1 i) ≤ constant * weight j := by
  have a : unit * |(j.1 i:ℝ)| ≤ weight j := by
    have e := (bound i j).trans (factorBound j)
    rw [TorusGradient.component,abs_mul,abs_of_pos unitPos,factor,pow_one] at e
    exact e
  have b := (inv_mul_cancel_left₀ unitPos.ne' |(j.1 i:ℝ)|).symm.le.trans
    (mul_le_mul_of_nonneg_left a (inv_nonneg.mpr unitPos.le))
  unfold offset constant
  have c := abs_add_le (j.1 i:ℝ) (1/2)
  rw [abs_of_pos (by norm_num : (0:ℝ) < 1/2)] at c
  linarith [oneWeight j]

theorem majorant {s : ℕ} (hs : 3 ≤ s) (k : K) (a : Component) :
    ((factor s (k,a))⁻¹)^2 ≤ constant^6 *
      (profile (k 0) * (profile (k 1) * profile (k 2))) := by
  have e : offset (k 0) * (offset (k 1) * offset (k 2)) ≤ constant^3 * factor s (k,a) := by
    have h := mul_le_mul (upper (k,a) 0)
      (mul_le_mul (upper (k,a) 1) (upper (k,a) 2) (offsetPos _).le
        ((offsetPos _).le.trans (upper (k,a) 1))) (mul_nonneg (offsetPos _).le (offsetPos _).le)
      ((offsetPos _).le.trans (upper (k,a) 0))
    have pos : 0 < constant := add_pos zero_lt_one (inv_pos.mpr unitPos)
    refine h.trans ?_
    unfold factor
    convert mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (oneWeight (k,a)) hs)
      (pow_nonneg pos.le 3) using 1
    ring
  have h := pow_le_pow_left₀ (mul_nonneg (offsetPos _).le
    (mul_nonneg (offsetPos _).le (offsetPos _).le)) e 2
  have p := pos s (k,a)
  have p₀ := offsetPos (k 0)
  have p₁ := offsetPos (k 1)
  have p₂ := offsetPos (k 2)
  unfold profile
  field_simp
  convert h using 1 <;> ring

def envelope (s : ℕ) (hs : 3 ≤ s) : H :=
  ⟨fun j => (factor s j)⁻¹,by
    apply memℓp_gen
    refine (summable_prod_of_nonneg (fun _ => Real.rpow_nonneg (norm_nonneg _) _)).mpr
      ⟨fun _ => (hasSum_fintype _).summable,?_⟩
    simp only [tsum_fintype,ENNReal.toReal_ofNat,Real.rpow_two,Real.norm_eq_abs,sq_abs]
    apply summable_sum
    intro a _
    exact Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
      (fun k => majorant hs k a) (three.mul_left _)⟩


def magnitude (u : H) : H :=
  ⟨fun j => |u j|,memℓp_gen (by
    simpa only [Real.norm_eq_abs,abs_abs] using (lp.memℓp u).summable (by norm_num))⟩

theorem normMagnitude (u : H) : ‖magnitude u‖ = ‖u‖ := by
  rw [lp.norm_eq_tsum_rpow (by norm_num) (magnitude u),lp.norm_eq_tsum_rpow (by norm_num) u]
  simp [magnitude,Real.norm_eq_abs]

theorem absolute {s : ℕ} (hs : 3 ≤ s) (u : H) :
    Summable (fun j => |lower s u j|) ∧
    ∑' j, |lower s u j| ≤ ‖envelope s hs‖ * ‖u‖ := by
  have h : HasSum (fun j => |lower s u j|) ⟪envelope s hs,magnitude u⟫ := by
    refine (lp.hasSum_inner (𝕜 := ℝ) (envelope s hs) (magnitude u)).congr_fun fun j => ?_
    rw [Real.inner_apply,lower,applyMul,abs_mul,abs_of_pos (inv_pos.mpr (pos s j))]
    rfl
  refine ⟨h.summable,?_⟩
  rw [h.tsum_eq,← normMagnitude u]
  exact le_trans (le_abs_self _) (norm_inner_le_norm (𝕜 := ℝ) _ _)

theorem sumComponent {s : ℕ} (hs : 3 ≤ s) (u : H) (a : Component) :
    Summable (fun k : K => |lower s u (k,a)|) ∧
    ∑' k, |lower s u (k,a)| ≤ ‖envelope s hs‖ * ‖u‖ := by
  have inj : Function.Injective (fun k : K => (k,a)) := fun _ _ e => congrArg Prod.fst e
  have h := (absolute hs u).1
  have h' := h.comp_injective inj
  exact ⟨h',(Summable.tsum_le_tsum_of_inj _ inj (fun _ _ => abs_nonneg _) (fun _ => le_rfl)
    h' h).trans (absolute hs u).2⟩

theorem coeffNorm (u : H) (a : Component) (k : K) :
    ‖coefficient u a k‖ ≤ |u (k,a)| + |u (-k,a)| := by
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  simp only [coefficient,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith [abs_add_le (u (k,a)) (u (-k,a)),abs_sub (u (k,a)) (u (-k,a))]

theorem series {s : ℕ} (hs : 3 ≤ s) (u : H) (a : Component) :
    Summable (fun k => ‖coefficient (lower s u) a k‖) ∧
    ∑' k, ‖coefficient (lower s u) a k‖ ≤ 2 * ‖envelope s hs‖ * ‖u‖ := by
  let g := fun k : K => |lower s u (k,a)|
  have hg : Summable g := (sumComponent hs u a).1
  have neg : Summable (fun k => g (-k)) := hg.comp_injective neg_injective
  have h := Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (coeffNorm (lower s u) a) (hg.add neg)
  refine ⟨h,(h.tsum_le_tsum (coeffNorm (lower s u) a) (hg.add neg)).trans ?_⟩
  rw [hg.tsum_add neg,show ∑' k, g (-k) = ∑' k, g k from (Equiv.neg K).tsum_eq g]
  have hb : ∑' k, g k ≤ ‖envelope s hs‖ * ‖u‖ := (sumComponent hs u a).2
  linarith

end Gravity.TorusSummability
