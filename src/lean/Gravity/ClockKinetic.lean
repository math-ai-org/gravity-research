module
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.MeanValue
public import Gravity.Equilibrium

/-! Appendix J.3 in a normal frame. The six independent entries of the
symmetric momentum and the scalar momentum are independent coordinates.
The free data statement about analytic constraint solutions is an explicit
input. The computation starts before the kinetic function is known. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockKinetic
open Filter Topology

abbrev I := Fin 3
abbrev X := Fin 7 → ℝ

/-- Diagonal entries first, followed by 01, 02, 12. Coordinate 6 is s. -/
def slot : I → I → Fin 7 := ![![0,3,4], ![3,1,5], ![4,5,2]]

def axis (a : Fin 7) : X := Pi.single a 1

theorem swap (i j : I) : slot i j = slot j i := by revert i j; decide

theorem diag (i j k : I) : axis (slot k k) (slot i j) = if i = k ∧ j = k then 1 else 0 := by
  simp only [axis, Pi.single_apply]
  congr 1
  apply propext
  revert i j k
  decide

theorem column (i j k : I) : axis (slot i j) (slot k j) = if k = i then 1 else 0 := by
  simp only [axis, Pi.single_apply]
  congr 1
  apply propext
  revert i j k
  decide

def divP (T : I → X) (i : I) : ℝ := ∑ j, T j (slot i j)

def liftDiv (w : I → ℝ) (j : I) : X := w j • axis (slot j j)

theorem rightInverse (w : I → ℝ) (i : I) : divP (liftDiv w) i = w i := by
  simp [divP, liftDiv, diag]

/-- Symmetry of the output forces the factor through divergence to be
scalar. The input includes the seventh (scalar momentum) direction. -/
theorem scalarResponse (D : I → I → X →L[ℝ] ℝ) (sym : ∀ i j, D i j = D j i)
    (silent : ∀ T, (∀ i, divP T i = 0) → ∀ i, ∑ j, D i j (T j) = 0) :
    ∀ i j h, D i j h = D 0 0 (axis 0) * h (slot i j) := by
  let L (i k : I) := D i k (axis (slot k k))
  have factor (i j : I) (h : X) :
      D i j h = ∑ k, h (slot k j) * L i k := by
    let w (k : I) := h (slot k j)
    have t := silent (fun a => (if a = j then h else 0) - liftDiv w a)
      (by
        intro k
        change ∑ a, ((if a = j then h else (0 : X)) (slot k a) - liftDiv w a (slot k a)) = 0
        rw [Finset.sum_sub_distrib, show ∑ a, liftDiv w a (slot k a) = w k from rightInverse w k]
        simp [ite_apply, w]) i
    simpa [map_sub, apply_ite, liftDiv, Finset.sum_sub_distrib, sub_eq_zero, L, w] using t
  have off (i k : I) (ne : i ≠ k) : L i k = 0 := by
    unfold L
    rw [sym, factor]
    simp [diag, ne]
  have row (i j : I) (h : X) : D i j h = h (slot i j) * L i i := by
    rw [factor, Finset.sum_eq_single i]
    · intro k _ hk
      rw [off i k hk.symm, mul_zero]
    · simp
  intro i j h
  have eq := congrArg (fun d : X →L[ℝ] ℝ => d (axis (slot i 0))) (sym i 0)
  rw [row, row, ← swap i 0] at eq
  simp [axis] at eq
  rw [row, eq, mul_comm]
  rfl

/-- A scalar Jacobian in two independent coordinates has constant
coefficient on a connected open set, including in all other directions. -/
theorem constantSlope {U : Set X} (op : IsOpen U) (con : IsPreconnected U)
    (g : I → X → ℝ) (a : X → ℝ)
    (reg : ∀ i, ∀ x ∈ U, ContDiffAt ℝ 2 (g i) x)
    (jac : ∀ i, ∀ x ∈ U, ∀ h, fderiv ℝ (g i) x h = a x * h (slot i i)) :
    ∃ r, ∀ x ∈ U, a x = r := by
  have diff (i : I) (x : X) (hx : x ∈ U) :
      DifferentiableAt ℝ (fderiv ℝ (g i)) x :=
    ((reg i x hx).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have da (x : X) (hx : x ∈ U) : DifferentiableAt ℝ a x := by
    refine ((diff 0 x hx).clm_apply (differentiableAt_const (axis 0))).congr_of_eventuallyEq ?_
    filter_upwards [op.mem_nhds hx] with y hy
    simp [jac 0 y hy, axis, slot]
  refine op.exists_is_const_of_fderiv_eq_zero con
    (fun x hx => (da x hx).differentiableWithinAt) ?_
  intro x hx
  have pair (i : I) (v w : X) :
      fderiv ℝ (fderiv ℝ (g i)) x v w = fderiv ℝ a x v * w (slot i i) := by
    have eq : (fun y => fderiv ℝ (g i) y w) =ᶠ[𝓝 x] fun y => a y * w (slot i i) := by
      filter_upwards [op.mem_nhds hx] with y hy using jac i y hy w
    have t := congrArg (fun d : X →L[ℝ] ℝ => d v) (eq.fderiv_eq (𝕜 := ℝ))
    rw [((diff i x hx).hasFDerivAt.clm_apply (hasFDerivAt_const w x)).fderiv,
      ((da x hx).hasFDerivAt.mul_const _).fderiv] at t
    simpa [mul_comm] using t
  have rel (i : I) (v : X) :
      fderiv ℝ a x v = fderiv ℝ a x (axis (slot i i)) * v (slot i i) := by
    have t := ((reg i x hx).isSymmSndFDerivAt (by simp)).eq v (axis (slot i i))
    simpa [pair, axis] using t
  ext v
  rw [rel 0 v, rel 1 (axis (slot 0 0)), diag]
  simp

/-- Evenness on a neighborhood suffices for the zero initial gradient. -/
theorem evenOrigin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (df : DifferentiableAt ℝ f 0)
    (even : ∀ᶠ x in 𝓝 (0 : E), f (-x) = f x) : fderiv ℝ f 0 = 0 := by
  have atneg : HasFDerivAt f (fderiv ℝ f 0) ((-id) (0 : E)) := by simpa using df.hasFDerivAt
  have left := atneg.comp (0 : E) (hasFDerivAt_id (𝕜 := ℝ) (0 : E)).neg
  have t := left.unique (df.hasFDerivAt.congr_of_eventuallyEq even)
  ext v
  have h := congrArg (fun L : E →L[ℝ] ℝ => L v) t
  simp at h
  change fderiv ℝ f 0 v = 0
  linarith

theorem integrate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (op : IsOpen U) (con : IsPreconnected U) {f g : E → ℝ}
    (df : ∀ x ∈ U, DifferentiableAt ℝ f x) (dg : ∀ x ∈ U, DifferentiableAt ℝ g x)
    (same : ∀ x ∈ U, fderiv ℝ f x = fderiv ℝ g x) {x y : E} (hx : x ∈ U) (hy : y ∈ U) :
    f x - g x = f y - g y := by
  refine op.is_const_of_fderiv_eq_zero (𝕜 := ℝ) (f := f - g) con
    (fun z hz => ((df z hz).sub (dg z hz)).differentiableWithinAt) ?_ hx hy
  intro z hz
  rw [fderiv_sub (df z hz) (dg z hz), same z hz, sub_self]
  rfl

/-- The off-diagonal coordinate differentiates both symmetric entries. -/
def K (f : X → ℝ) (i j : I) (x : X) :=
  fderiv ℝ f x (axis (slot i j)) / (if i = j then 2 else 4)

def V (f : X → ℝ) (x : X) := fderiv ℝ f x (axis 6)

def trK (f : X → ℝ) (x : X) := K f 0 0 x + K f 1 1 x + K f 2 2 x

/-- Divergence part 2b W + e V q of the local bracket. -/
def R (f : X → ℝ) (b e : ℝ) (i j : I) (x : X) :=
  2*b*K f i j x + if i = j then e*V f x - 2*b*trK f x else 0

def response (f : X → ℝ) (b c e : ℝ) (x : X) (T : I → X) (u : I → ℝ) (i : I) :=
  (∑ j, fderiv ℝ (R f b e i j) x (T j)) +
    e*(trK f x*u i - 2*∑ j, K f i j x*u j) + 2*c*V f x*u i

theorem regularR {f : X → ℝ} {x : X} (smooth : ContDiffAt ℝ 3 f x) (b e : ℝ) (i j : I) :
    ContDiffAt ℝ 2 (R f b e i j) x := by
  have der := smooth.fderiv_right (m := 2) (by norm_num)
  have k (a d : I) : ContDiffAt ℝ 2 (K f a d) x :=
    (der.clm_apply contDiffAt_const).div_const _
  have v : ContDiffAt ℝ 2 (V f) x := der.clm_apply contDiffAt_const
  have tr : ContDiffAt ℝ 2 (trK f) x := ((k 0 0).add (k 1 1)).add (k 2 2)
  unfold R
  by_cases hij : i = j
  · simp only [ite_eq_left hij]
    exact (contDiffAt_const.mul (k i j)).add
      ((contDiffAt_const.mul v).sub (contDiffAt_const.mul tr))
  · simp only [ite_eq_right hij, add_zero]
    exact contDiffAt_const.mul (k i j)

theorem shearNonzero {f : X → ℝ} (reg : ContDiffAt ℝ 3 f 0)
    (nd : Function.Injective (fderiv ℝ (fderiv ℝ f) 0)) :
    ¬ ∀ᶠ x in 𝓝 (0 : X), K f 0 1 x = 0 := by
  intro zero
  have g : (fun x => fderiv ℝ f x (axis 3)) =ᶠ[𝓝 (0 : X)] fun _ => (0 : ℝ) := by
    filter_upwards [zero] with x hx
    simpa [K, slot] using hx
  have d := (reg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have eq := g.fderiv_eq (𝕜 := ℝ)
  rw [(d.hasFDerivAt.clm_apply (hasFDerivAt_const (axis 3) (0 : X))).fderiv,
    (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) (0 : X)).fderiv] at eq
  have h : axis 3 = 0 := by
    apply nd
    rw [map_zero]
    ext v
    rw [(reg.isSymmSndFDerivAt (by norm_num)).eq]
    simpa using congrArg (fun L : X →L[ℝ] ℝ => L v) eq
  simpa [axis] using congrFun h 3

def admissible (x : X) (T : I → X) (u : I → ℝ) := ∀ i, 2 * divP T i = x 6 * u i

/-- Tests with zero scalar gradient determine the entire Jacobian of R. -/
theorem gradientTest {f : X → ℝ} {b c e : ℝ} {x : X}
    (weak : ∀ T u, admissible x T u → ∀ i, response f b c e x T u i = 0) :
    ∀ i j v, fderiv ℝ (R f b e i j) x v =
      fderiv ℝ (R f b e 0 0) x (axis 0) * v (slot i j) := by
  refine scalarResponse (fun i j => fderiv ℝ (R f b e i j) x) ?_ ?_
  · intro i j
    have h : R f b e i j = R f b e j i := by
      funext z
      simp only [R, K, swap i j, eq_comm (a := i) (b := j)]
    rw [h]
  · intro T h i
    simpa [response] using weak T 0 (by intro k; simp [h]) i

theorem constantResponse {U : Set X} (op : IsOpen U) (con : IsPreconnected U)
    {f : X → ℝ} (reg : ∀ x ∈ U, ContDiffAt ℝ 3 f x) {b c e : ℝ}
    (weak : ∀ x ∈ U, ∀ T u, admissible x T u → ∀ i, response f b c e x T u i = 0) :
    ∃ r, ∀ x ∈ U, ∀ i j h, fderiv ℝ (R f b e i j) x h = r * h (slot i j) := by
  obtain ⟨r, hr⟩ := constantSlope op con (fun i => R f b e i i)
    (fun x => fderiv ℝ (R f b e 0 0) x (axis 0))
    (fun i x hx => regularR (reg x hx) b e i i)
    (fun i x hx => gradientTest (weak x hx) i i)
  exact ⟨r, fun x hx i j h => (gradientTest (weak x hx) i j h).trans
    (congrArg (· * h (slot i j)) (hr x hx))⟩

/-- Use a particular momentum jet to isolate the terms with a scalar
gradient. No restriction on the direction of the gradient is imposed. -/
theorem scalarTest {f : X → ℝ} {b c e r : ℝ} {x : X}
    (weak : ∀ T u, admissible x T u → ∀ i, response f b c e x T u i = 0)
    (jac : ∀ i j h, fderiv ℝ (R f b e i j) x h = r * h (slot i j)) (u : I → ℝ) (i : I) :
    r * (x 6 * u i / 2) + e*(trK f x*u i - 2*∑ j, K f i j x*u j) +
      2*c*V f x*u i = 0 := by
  let w (j : I) := x 6 * u j / 2
  have h := weak (liftDiv w) u (by intro j; rw [rightInverse]; unfold w; ring) i
  unfold response at h
  simp only [jac, ← Finset.mul_sum] at h
  rw [show ∑ j, liftDiv w j (slot i j) = w i from rightInverse w i] at h
  exact h

/-- The only input from the existence theory here is that the projected
jets include every jet satisfying the momentum equation when b or e is
nonzero. In particular this does not assume b ≠ 0. -/
theorem noLaplacian {f : X → ℝ} {b c e : ℝ} {U : Set X} (op : IsOpen U) (hz : 0 ∈ U)
    (reg : ContDiffAt ℝ 3 f 0) (nd : Function.Injective (fderiv ℝ (fderiv ℝ f) 0))
    (hc : c ≠ 0) (realized : X → (I → X) → (I → ℝ) → Prop)
    (free : (b ≠ 0 ∨ e ≠ 0) → ∀ x ∈ U, ∀ T u, admissible x T u → realized x T u)
    (live : ∃ x T u i, realized x T u ∧ V f x ≠ 0 ∧ u i ≠ 0)
    (weak : ∀ x T u, realized x T u → ∀ i, response f b c e x T u i = 0) :
    e = 0 ∧ b ≠ 0 := by
  have he : e = 0 := by
    by_contra h
    apply shearNonzero reg nd
    filter_upwards [op.mem_nhds hz] with x hx
    have w := fun T u a => weak x T u (free (.inr h) x hx T u a)
    have t := scalarTest w (gradientTest w) ![0,1,0] 0
    simp [Fin.sum_univ_three, h] at t
    exact t
  refine ⟨he, ?_⟩
  intro hb
  obtain ⟨x, T, u, i, atx, v, g⟩ := live
  have t := weak x T u atx i
  have zero (j : I) : R f 0 0 i j = fun _ => 0 := by funext y; simp [R]
  simp [response, zero, hb, he, hc, v, g] at t

theorem integratedResponse {U : Set X} (op : IsOpen U) (con : IsPreconnected U)
    (hz : 0 ∈ U) {f : X → ℝ} (reg : ∀ x ∈ U, ContDiffAt ℝ 3 f x)
    (even : ∀ᶠ x in 𝓝 (0 : X), f (-x) = f x) {b e r : ℝ}
    (jac : ∀ x ∈ U, ∀ i j h, fderiv ℝ (R f b e i j) x h = r * h (slot i j)) :
    ∀ x ∈ U, ∀ i j, R f b e i j x = r * x (slot i j) := by
  intro x hx i j
  have d (y : X) := (hasFDerivAt_apply (𝕜 := ℝ) (slot i j) y).const_mul r
  have base := evenOrigin ((reg 0 hz).differentiableAt (by norm_num)) even
  have t := integrate op con (f := R f b e i j) (g := fun y => r * y (slot i j))
    (fun y hy => (regularR (reg y hy) b e i j).differentiableAt (by norm_num))
    (fun y _ => (d y).differentiableAt) (by
      intro y hy
      ext h
      rw [jac y hy, (d y).fderiv]
      rfl) hx hz
  have init : R f b e i j 0 = 0 := by simp [R, trK, K, V, base]
  simpa [init, sub_eq_zero] using t

def trP (x : X) := x 0 + x 1 + x 2

theorem inverseTrace {f : X → ℝ} {b r : ℝ} {x : X} (hb : b ≠ 0)
    (h : ∀ i j, R f b 0 i j x = r * x (slot i j)) (i j : I) :
    K f i j x = r / (2*b) * (x (slot i j) - if i = j then trP x/2 else 0) := by
  have t : -4*b*trK f x = r*trP x := by
    have h0 := h 0 0
    have h1 := h 1 1
    have h2 := h 2 2
    simp [R, slot, trK, trP] at h0 h1 h2 ⊢
    linarith
  have w := h i j
  unfold R at w
  by_cases hij : i = j <;> simp only [hij, ↓reduceIte] at w ⊢ <;>
    field_simp <;> linarith

/-- A(P:P − tr(P)²/2) + Zs²/2 in the independent coordinates. -/
def kinetic (A Z : ℝ) (x : X) :=
  A * (x 0*x 0 + x 1*x 1 + x 2*x 2 + 2*(x 3*x 3 + x 4*x 4 + x 5*x 5)
    - (1/2)* (trP x*trP x)) + (Z/2)*(x 6*x 6)

theorem kineticDiff (A Z : ℝ) (x : X) :
    DifferentiableAt ℝ (kinetic A Z) x ∧ ∀ v : X,
    fderiv ℝ (kinetic A Z) x v =
      A * (2*(x 0*v 0 + x 1*v 1 + x 2*v 2) + 4*(x 3*v 3 + x 4*v 4 + x 5*v 5)
        - trP x*trP v) + Z*x 6*v 6 := by
  have h (i : Fin 7) := hasFDerivAt_apply (𝕜 := ℝ) i x
  have sq (i : Fin 7) := (h i).fun_mul (h i)
  have tr := ((h 0).fun_add (h 1)).fun_add (h 2)
  have der := (((((sq 0).fun_add (sq 1)).fun_add (sq 2)).fun_add
    ((((sq 3).fun_add (sq 4)).fun_add (sq 5)).const_mul 2)).fun_sub
      ((tr.fun_mul tr).const_mul (1/2))).const_mul A
  have d := der.fun_add ((sq 6).const_mul (Z/2))
  refine ⟨d.differentiableAt, fun v => ?_⟩
  unfold kinetic trP
  rw [d.fderiv]
  simp
  ring

theorem kineticGradient {f : X → ℝ} {A Z : ℝ} {x : X}
    (k : ∀ i j, K f i j x = A * (x (slot i j) - if i = j then trP x/2 else 0))
    (v : V f x = Z * x 6) : fderiv ℝ f x = fderiv ℝ (kinetic A Z) x := by
  have same (a : Fin 7) :
      fderiv ℝ f x (axis a) = fderiv ℝ (kinetic A Z) x (axis a) := by
    rw [(kineticDiff A Z x).2]
    have k0 := k 0 0
    have k1 := k 1 1
    have k2 := k 2 2
    have k3 := k 0 1
    have k4 := k 0 2
    have k5 := k 1 2
    simp [K, slot, V] at k0 k1 k2 k3 k4 k5 v
    fin_cases a <;> norm_num [axis, Pi.single_apply, trP] at * <;> linarith
  ext h
  have expansion : h = ∑ a, h a • axis a := by
    funext i
    simp [Finset.sum_apply, axis, Pi.single_apply]
  rw [expansion, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, map_smul, same]

/-- Theorem J.3 after projecting local solutions to their first momentum
jets and reducing the smeared bracket to its pointwise response. Neither
quadraticity nor the off-constraint displacement law is an input. -/
theorem classify {U : Set X} (op : IsOpen U) (con : IsPreconnected U) (hz : 0 ∈ U)
    {f : X → ℝ} (reg : ∀ x ∈ U, ContDiffAt ℝ 3 f x)
    (even : ∀ᶠ x in 𝓝 (0 : X), f (-x) = f x)
    (nd : Function.Injective (fderiv ℝ (fderiv ℝ f) 0))
    {b c e : ℝ} (hc : c ≠ 0) (realized : X → (I → X) → (I → ℝ) → Prop)
    (free : (b ≠ 0 ∨ e ≠ 0) → ∀ x ∈ U, ∀ T u, admissible x T u → realized x T u)
    (live : ∃ x T u i, realized x T u ∧ V f x ≠ 0 ∧ u i ≠ 0)
    (weak : ∀ x T u, realized x T u → ∀ i, response f b c e x T u i = 0) :
    e = 0 ∧ b ≠ 0 ∧ ∃ A Z : ℝ, A ≠ 0 ∧ Z ≠ 0 ∧ b*A = -2*c*Z ∧
      (∀ x ∈ U, f x = f 0 + kinetic A Z x) ∧
      ∀ x ∈ U, ∀ (T : I → X) (u : I → ℝ) i, response f b c e x T u i =
        b*A*(2*divP T i - x 6*u i) := by
  obtain ⟨he,hb⟩ := noLaplacian op hz (reg 0 hz) nd hc realized free live weak
  subst e
  have w := fun x hx T u a => weak x T u (free (.inl hb) x hx T u a)
  obtain ⟨r, jac⟩ := constantResponse op con reg w
  let A := r / (2*b)
  let Z := -r / (4*c)
  have k := fun x hx => inverseTrace hb (integratedResponse op con hz reg even jac x hx)
  have ha : A ≠ 0 := by
    intro h
    apply shearNonzero (reg 0 hz) nd
    filter_upwards [op.mem_nhds hz] with x hx
    rw [k x hx, show r / (2*b) = 0 from h, zero_mul]
  have hz' : Z ≠ 0 := by
    have hr : r ≠ 0 := fun h => ha (by simp [A, h])
    exact div_ne_zero (neg_ne_zero.mpr hr) (mul_ne_zero (by norm_num) hc)
  have scale : b*A = r/2 := by unfold A; field_simp
  have match_ : b*A = -2*c*Z := by rw [scale]; unfold Z; field_simp; ring
  have vel (x : X) (hx : x ∈ U) : V f x = Z*x 6 := by
    have t := scalarTest (w x hx) (jac x hx) (fun _ => 1) 0
    unfold Z
    field_simp
    linarith
  refine ⟨rfl, hb, A, Z, ha, hz', match_, ?_, ?_⟩
  · intro x hx
    have t := integrate (f := f) (g := kinetic A Z) op con
      (fun y hy => (reg y hy).differentiableAt (by norm_num))
      (fun y _ => (kineticDiff A Z y).1)
      (fun y hy => kineticGradient (k y hy) (vel y hy)) hx hz
    rw [show kinetic A Z 0 = 0 by simp [kinetic, trP]] at t
    linarith
  · intro x hx T u i
    simp only [response, jac x hx, ← Finset.mul_sum, zero_mul, add_zero, divP]
    have t := scalarTest (w x hx) (jac x hx) u i
    rw [scale]
    linarith


/-- Flat data in the energy-sign examples. The coordinate x is the
scalar field. Its gradient points in direction 0. -/
def flat (t x : ℝ) : X := ![x/2, x/2, 0, 0, 0, t, 1]

def flatJet (t x : ℝ) (j : I) : X :=
  if j = 0 then deriv (flat t) x else 0

theorem flatConstraints (x t A : ℝ) :
    admissible (flat t x) (flatJet t x) ![1,0,0] ∧
    kinetic A 1 (flat t x) - A/2 = 2*A*t^2 + (1-A)/2 := by
  have d : HasDerivAt (flat t) (![1/2,1/2,0,0,0,0,0] : X) x := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i <;> simp [flat] <;>
      first | exact hasDerivAt_const _ _ | simpa using (hasDerivAt_id' x).div_const 2
  constructor
  · intro i
    fin_cases i <;> norm_num [divP, Fin.sum_univ_three, flatJet, d.deriv, slot, flat]
  · simp [kinetic, flat, trP]
    ring

/-- With b = −1 and Z = 1 the same weak-closure relation permits a
negative wave coefficient, or negative transverse energy at unit speed. -/
theorem energySigns (x : ℝ) :
    (∀ A t : ℝ, (A = 1 ∧ t = 0) ∨ (A = -1 ∧ t = 1 / Real.sqrt 2) →
      admissible (flat t x) (flatJet t x) ![1,0,0] ∧
      kinetic A 1 (flat t x) - A/2 = 0 ∧
      (-1)*A = -2*(A/2)*1 ∧
      ((-1)*A < 0 ∨ ((-1)*A = 1 ∧ A/2 < 0 ∧ A < 0))) := by
  intro A t h
  refine ⟨(flatConstraints x t A).1, ?_⟩
  rw [(flatConstraints x t A).2]
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · norm_num
  · norm_num [div_pow, Real.sq_sqrt]

end Gravity.ClockKinetic
