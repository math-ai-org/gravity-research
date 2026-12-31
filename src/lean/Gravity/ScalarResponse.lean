module
public import Gravity.ScalarLocalization

/-! The continuum scalar quadratic form determines the lapse, shift
and spatial metric. Carrier gradients are actual Fréchet derivatives. -/
noncomputable section
@[expose] public section
namespace Gravity.ScalarResponse
open ScalarProbe ScalarLocalization MeasureTheory
open scoped ContDiff

abbrev Profile := Patch → ℝ
def Test (f : Profile) := ContDiff ℝ ∞ f ∧ HasCompactSupport f

def grad (f : Profile) (x : Patch) (i : Fin 3) := fderiv ℝ f x (EuclideanSpace.single i 1)
def angle (k : Vec) : Patch →L[ℝ] ℝ := ∑ i, k i • EuclideanSpace.proj i

theorem angleAxis (k : Vec) (i : Fin 3) : angle k (EuclideanSpace.single i 1) = k i := by
  simp [angle, EuclideanSpace.single, PiLp.single_apply, mul_ite]

def cosine (k : Vec) (f : Profile) (x : Patch) := Real.cos (angle k x) * f x
def sine (k : Vec) (f : Profile) (x : Patch) := Real.sin (angle k x) * f x

theorem gradients {f : Profile} (h : Test f) (k : Vec) (x : Patch) (D : Mat) :
    quadratic D (grad (cosine k f) x) + quadratic D (grad (sine k f) x) -
      quadratic D (grad f x) = (f x)^2 * quadratic D k := by
  have df := (h.1.differentiable (by simp) x).hasFDerivAt
  have da := (angle k).hasFDerivAt (x := x)
  have dc : grad (cosine k f) x = fun i => Real.cos (angle k x) * grad f x i -
      Real.sin (angle k x) * f x * 1 * k i := by
    funext i
    unfold grad cosine
    rw [(da.cos.fun_mul df).fderiv]
    simp [angleAxis]; ring
  have ds : grad (sine k f) x = fun i => Real.sin (angle k x) * grad f x i +
      Real.cos (angle k x) * f x * 1 * k i := by
    funext i
    unfold grad sine
    rw [(da.sin.fun_mul df).fderiv]
    simp [angleAxis]; ring
  rw [dc,ds]
  simpa using carrier D (grad f x) k (f x) (angle k x) 1

structure Coeff where
  A : Profile
  β : Patch → Vec
  D : Patch → Mat
  time : Continuous A
  shift : ∀ i, Continuous fun x => β x i
  space : ∀ i j, Continuous fun x => D x i j
  sym : ∀ x i j, D x i j = D x j i

def density (C : Coeff) (p f : Profile) (x : Patch) :=
  (p x)^2 * C.A x + 2 * (p x * ∑ i, C.β x i * grad f x i) + quadratic (C.D x) (grad f x)

def form (C : Coeff) (p f : Profile) := ∫ x, density C p f x

theorem finite (C : Coeff) {p f : Profile} (hp : Test p) (hf : Test f) :
    Integrable (density C p f) := by
  have der (i : Fin 3) : Continuous (fun x => grad f x i) :=
    (hf.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have cg (i : Fin 3) : HasCompactSupport (fun x => grad f x i) :=
    (hf.2.fderiv ℝ).comp_left (g := fun A : Patch →L[ℝ] ℝ => A (EuclideanSpace.single i 1)) rfl
  unfold density quadratic
  refine Integrable.fun_add (Integrable.fun_add ?_ ?_) ?_
  · simp only [sq]
    exact ((hp.1.continuous.mul hp.1.continuous).mul C.time).integrable_of_hasCompactSupport
      hp.2.mul_right.mul_right
  · have c : Continuous (fun x => ∑ i, C.β x i * grad f x i) :=
      continuous_finsetSum _ fun i _ => (C.shift i).mul (der i)
    exact ((hp.1.continuous.mul c).integrable_of_hasCompactSupport hp.2.mul_right).const_mul 2
  · refine integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => ?_))
    exact (((C.space i j).mul (der i)).mul (der j)).integrable_of_hasCompactSupport
      (cg j).mul_left

theorem zeroTest : Test 0 := ⟨contDiff_const, HasCompactSupport.zero⟩

theorem injective (C : Coeff) (tests : ∀ p f, Test p → Test f → form C p f = 0) :
    (∀ x, C.A x = 0) ∧ (∀ x i, C.β x i = 0) ∧ (∀ x i j, C.D x i j = 0) := by
  have time : ∀ x, C.A x = 0 := by
    apply localize (μ := volume) C.time
    intro p h hc
    simpa [form,density,quadratic,grad] using tests p 0 ⟨h,hc⟩ zeroTest
  have space : ∀ x i j, C.D x i j = 0 := by
    refine spatial (μ := volume) C.sym C.space (fun k _ f h hc => ?_)
    have hf : Test f := ⟨h,hc⟩
    have ac : Test (cosine k f) := ⟨(angle k).contDiff.cos.mul h,hc.mul_left⟩
    have asn : Test (sine k f) := ⟨(angle k).contDiff.sin.mul h,hc.mul_left⟩
    have eq : (fun x => f x ^ 2 * quadratic (C.D x) k) =
        (fun x => density C 0 (cosine k f) x + density C 0 (sine k f) x - density C 0 f x) := by
      funext x
      simp [density,gradients hf]
    have i := finite C zeroTest ac
    have j := finite C zeroTest asn
    rw [eq,integral_sub (i.fun_add j) (finite C zeroTest hf), integral_add i j]
    change form C 0 _ + form C 0 _ - form C 0 f = 0
    rw [tests _ _ zeroTest ac,tests _ _ zeroTest asn,tests _ _ zeroTest hf]
    ring
  refine ⟨time,shift (μ := volume) C.shift ?_,space⟩
  intro p f hp hc hf hd
  have h := tests p f ⟨hp,hc⟩ ⟨hf,hd⟩
  simp only [form,density,time,quadratic,space,mul_zero,zero_mul,zero_add,Finset.sum_const_zero,
    add_zero,integral_const_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (by norm_num)


def sub (C D : Coeff) : Coeff where
  A := C.A - D.A
  β x := C.β x - D.β x
  D x := C.D x - D.D x
  time := C.time.sub D.time
  shift i := (C.shift i).sub (D.shift i)
  space i j := (C.space i j).sub (D.space i j)
  sym x i j := by simp [C.sym x i j, D.sym x i j]

theorem equal (C D : Coeff) (agree : ∀ p f, Test p → Test f → form C p f = form D p f) :
    C.A = D.A ∧ C.β = D.β ∧ C.D = D.D := by
  have h := injective (sub C D) (by
    intro p f hp hf
    have eq : density (sub C D) p f = fun x => density C p f x - density D p f x := by
      funext x
      simp only [sub,density,quadratic,Matrix.sub_apply,Pi.sub_apply,sub_mul,mul_sub,
        Finset.sum_sub_distrib]
      ring
    rw [form,eq,integral_sub (finite C hp hf) (finite D hp hf)]
    exact sub_eq_zero.mpr (agree p f hp hf))
  exact ⟨funext (fun x => sub_eq_zero.mp (h.1 x)),
    funext (fun x => funext (fun i => sub_eq_zero.mp (h.2.1 x i))),
    funext (fun x => Matrix.ext (fun i j => sub_eq_zero.mp (h.2.2 x i j)))⟩

structure ADM where
  C : Coeff
  N : Profile
  r : Profile
  q : Patch → Mat
  lapse : ∀ x, 0 < N x
  volume : ∀ x, 0 < r x
  det : ∀ x, (q x).det = r x ^ 2
  time : ∀ x, C.A x = N x / r x
  space : ∀ x, C.D x = (N x*r x) • (q x)⁻¹

theorem recover (M N : ADM) (agree : ∀ p f, Test p → Test f → form M.C p f = form N.C p f) :
    M.N = N.N ∧ M.C.β = N.C.β ∧ M.q = N.q := by
  obtain ⟨time,shift,space⟩ := equal M.C N.C agree
  have recov (x : Patch) := ScalarProbe.reconstruct (M.N x) (M.r x) (M.C.A x) (N.N x)
    (M.q x) (M.C.D x) (M.lapse x) (M.volume x) (M.det x) (M.time x) (M.space x) (N.lapse x)
    (by
      rw [time,space,N.time,N.space,determinant _ _ _ (N.volume x) (N.det x)]
      have h := N.volume x
      field_simp)
  refine ⟨funext (fun x => (recov x).1.symm),shift,funext (fun x => ?_)⟩
  have r : M.r x = N.r x := by
    rw [← (recov x).2.1,time,N.time]
    have hn := N.lapse x
    have hr := N.volume x
    field_simp
  have e := (recov x).2.2
  rw [r,space] at e
  have n := ScalarProbe.reconstruct (N.N x) (N.r x) (N.C.A x) (N.N x)
    (N.q x) (N.C.D x) (N.lapse x) (N.volume x) (N.det x) (N.time x) (N.space x) (N.lapse x)
    (by
      rw [N.time,N.space,determinant _ _ _ (N.volume x) (N.det x)]
      have h := N.volume x
      field_simp)
  exact e.symm.trans n.2.2

end Gravity.ScalarResponse
