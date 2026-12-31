module
public import Gravity.TorusSynthesis
public import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-! Construct multiplication by continuous matrix fields in the
unweighted Fourier space. The matrices act on eleven real components. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusMultiplication
open TorusModes TorusParseval TorusFrame TorusSynthesis MeasureTheory
open scoped RealInnerProductSpace

abbrev MatrixField := C(Torus, Components →L[ℝ] Components)

def Acts (A : MatrixField) (M : H →L[ℝ] H) :=
  ∀ p : H, ∀ᵐ x ∂volume48, read 0 (M p) x = A x (read 0 p x)

theorem image (A : MatrixField) (p : H) :
    ∃ y : H, ∀ᵐ x ∂volume48, read 0 y x = A x (read 0 p x) := by
  have mem : MemLp (read 0 p) 2 volume48 := memLp_pi_iff.mpr (TorusSynthesis.mem p)
  have ev : Continuous (fun x : Torus × Components => A x.1 x.2) := by fun_prop
  have m : MemLp (fun x => A x (read 0 p x)) 2 volume48 := by
    refine (mem.const_smul ‖A‖).mono ?_ ?_
    · exact ev.comp_aestronglyMeasurable
        (aestronglyMeasurable_id.prodMk mem.aestronglyMeasurable)
    · exact Filter.Eventually.of_forall fun x => by
        rw [Pi.smul_apply,norm_smul,Real.norm_of_nonneg (norm_nonneg A)]
        exact ((A x).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (A.norm_coe_le_norm x) (norm_nonneg _))
  exact onto (memLp_pi_iff.mp m)

def square (u : Components) := ∑ a, u a * u a

theorem upper (u : Components) : ‖u‖^2 ≤ square u := by
  have e : ‖u‖ ≤ Real.sqrt (square u) := by
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
    intro i
    apply Real.le_sqrt_of_sq_le
    rw [Real.norm_eq_abs,sq_abs,sq]
    exact Finset.single_le_sum (f := fun j => u j * u j)
      (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i)
  exact (Real.le_sqrt (norm_nonneg _) (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)).mp e

theorem pointwise (A : MatrixField) (x : Torus) (u : Components) :
    square (A x u) ≤ (11 * ‖A‖^2) * square u := by
  have v (i : Component) : A x u i * A x u i ≤ ‖A‖^2 * square u := by
    have one : ‖A x u i‖ ≤ ‖A‖ * ‖u‖ :=
      (norm_le_pi_norm _ i).trans (((A x).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (A.norm_coe_le_norm x) (norm_nonneg _)))
    have h := pow_le_pow_left₀ (norm_nonneg _) one 2
    rw [Real.norm_eq_abs,sq_abs,mul_pow, sq (A x u i)] at h
    exact h.trans (mul_le_mul_of_nonneg_left (upper u) (sq_nonneg _))
  refine (Finset.sum_le_sum fun i _ => v i).trans_eq ?_
  simp [Component,mul_assoc]

theorem bound (A : MatrixField) {p u : H}
    (h : ∀ᵐ x ∂volume48, read 0 u x = A x (read 0 p x)) :
    ‖u‖ ≤ Real.sqrt 11 * ‖A‖ * ‖p‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,Real.sq_sqrt (by norm_num),← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq (x := p),(TorusSynthesis.inner u u).2,(TorusSynthesis.inner p p).2,
    ← integral_const_mul]
  apply integral_mono_ae (TorusSynthesis.inner u u).1
    ((TorusSynthesis.inner p p).1.const_mul _)
  filter_upwards [h] with x hx
  change square (read 0 u x) ≤ (11 * ‖A‖^2) * square (read 0 p x)
  rw [hx]
  exact pointwise A _ _

theorem lift (A : MatrixField) : ∃ M : H →L[ℝ] H, Acts A M ∧ ‖M‖ ≤ Real.sqrt 11 * ‖A‖ := by
  choose f hf using image A
  let l : H →ₗ[ℝ] H := {
    toFun := f
    map_add' := by
      intro x y
      apply TorusSynthesis.unique
      filter_upwards [hf (x+y),hf x,hf y,readAdd 0 x y,readAdd 0 (f x) (f y)] with t a b c d e
      rw [a,d,map_add,e,b,c]
    map_smul' := by
      intro r x
      apply TorusSynthesis.unique
      filter_upwards [hf (r • x),hf x,TorusSynthesis.scale r x,TorusSynthesis.scale r (f x)]
        with t a b c d
      change read 0 (f (r • x)) t = read 0 (r • f x) t
      rw [a,c,map_smul,d,b] }
  have h (x : H) : ‖l x‖ ≤ Real.sqrt 11 * ‖A‖ * ‖x‖ := bound A (hf x)
  exact ⟨l.mkContinuous _ h,hf,ContinuousLinearMap.opNorm_le_bound _ (by positivity) h⟩

def operator : MatrixField →L[ℝ] H →L[ℝ] H :=
  let l : MatrixField →ₗ[ℝ] H →L[ℝ] H := {
    toFun := fun A => (lift A).choose
    map_add' := by
      intro A B
      apply ContinuousLinearMap.ext
      intro x
      apply TorusSynthesis.unique
      filter_upwards [(lift (A+B)).choose_spec.1 x,(lift A).choose_spec.1 x,
        (lift B).choose_spec.1 x,readAdd 0 ((lift A).choose x) ((lift B).choose x)]
        with t a b c d
      change read 0 ((lift (A+B)).choose x) t =
        read 0 ((lift A).choose x + (lift B).choose x) t
      rw [a,d,b,c]
      rfl
    map_smul' := by
      intro r A
      apply ContinuousLinearMap.ext
      intro x
      apply TorusSynthesis.unique
      filter_upwards [(lift (r • A)).choose_spec.1 x,(lift A).choose_spec.1 x,
        TorusSynthesis.scale r ((lift A).choose x)] with t a b c
      change read 0 ((lift (r • A)).choose x) t = read 0 (r • (lift A).choose x) t
      rw [a,c,b]
      rfl }
  l.mkContinuous (Real.sqrt 11) (fun A => (lift A).choose_spec.2)

theorem action (A : MatrixField) : Acts A (operator A) := (lift A).choose_spec.1

theorem compose {A B C : MatrixField} (e : ∀ x u, A x (B x u) = C x u) :
    (operator A).comp (operator B) = operator C := by
  apply ContinuousLinearMap.ext
  intro p
  apply TorusSynthesis.unique
  filter_upwards [action A (operator B p),action B p,action C p] with x a b c
  rw [ContinuousLinearMap.comp_apply,a,b,c,e]

theorem invertible {A B : MatrixField}
    (left : ∀ x u, B x (A x u) = u) (right : ∀ x u, A x (B x u) = u) :
    (operator A).IsInvertible := by
  have l (p : H) : operator B (operator A p) = p := by
    apply TorusSynthesis.unique
    filter_upwards [action B (operator A p),action A p] with x a b
    rw [a,b,left]
  have r (p : H) : operator A (operator B p) = p := by
    apply TorusSynthesis.unique
    filter_upwards [action A (operator B p),action B p] with x a b
    rw [a,b,right]
  let e := ContinuousLinearEquiv.ofContinuousLinearMap (operator A) (operator B)
    (ContinuousLinearMap.ext r) (ContinuousLinearMap.ext l)
  exact ⟨e,rfl⟩

def scalar (a : C(Torus,ℝ)) : MatrixField :=
  ⟨fun x => a x • ContinuousLinearMap.id ℝ Components, by fun_prop⟩

theorem scalarValue (a : C(Torus,ℝ)) (x : Torus) (u : Components) :
    scalar a x u = a x • u := rfl

theorem symmetric (a : C(Torus,ℝ)) (p u : H) :
    ⟪operator (scalar a) p,u⟫ = ⟪p,operator (scalar a) u⟫ := by
  rw [(TorusSynthesis.inner _ _).2,(TorusSynthesis.inner p _).2]
  apply integral_congr_ae
  filter_upwards [action (scalar a) p,action (scalar a) u] with x b c
  simp only [b,c,scalarValue,Pi.smul_apply,smul_eq_mul,mul_left_comm,mul_assoc]

theorem commute (a : C(Torus,ℝ)) (B : MatrixField) (p : H) :
    operator (scalar a) (operator B p) = operator B (operator (scalar a) p) := by
  apply TorusSynthesis.unique
  filter_upwards [action (scalar a) (operator B p),action B p,action B (operator (scalar a) p),
    action (scalar a) p] with x b c d e
  rw [b,c,d,e,scalarValue,scalarValue,map_smul]

end Gravity.TorusMultiplication
