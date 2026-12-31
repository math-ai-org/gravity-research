module
public import Gravity.ScalarReadout

/-! Scalar perturbations of the action before eliminating velocities.
No extremum principle is used for the indefinite gravitational block. -/
noncomputable section
@[expose] public section
namespace Gravity.ScalarAction
open ScalarLocalization ScalarResponse ScalarReadout LegendreFlow MeasureTheory Filter
open scoped Topology

def shift (M : ADM) (k : Vec) (y : Patch) := ∑ i, M.C.β y i * k i

/-- The inverse metric contraction in ADM coordinates, with the scalar
velocity still free. -/
def matter (M : ADM) (k : Vec) (u : ℝ) (y : Patch) :=
  -(M.N y * M.r y) / 2 * (-(u^2) / (M.N y)^2 +
    2*u*shift M k y / (M.N y)^2 +
    quadratic (M.q y)⁻¹ k - (shift M k y)^2 / (M.N y)^2)

theorem split (M : ADM) (k : Vec) (u : ℝ) (y : Patch) :
    matter M k u y = ((u - shift M k y)^2 / M.C.A y - quadratic (M.C.D y) k)/2 := by
  have e : quadratic (M.C.D y) k = M.N y * M.r y * quadratic (M.q y)⁻¹ k := by
    rw [M.space]
    simp only [quadratic,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]
  rw [matter,M.time,e]
  have a := M.lapse y
  have b := M.volume y
  field_simp
  ring

def slope (M : ADM) (p f : Profile) (y : Patch) :=
  M.C.A y * p y + shift M (grad f y) y

def integrand (M : ADM) (b : Profile) (k : Patch → Vec) (p f : Profile)
    (r : ℝ) (u : Profile) (y : Patch) :=
  (b y + r*p y) * u y - matter M (fun i => k y i + r*grad f y i) (u y) y

/-- Completing the square at an arbitrary velocity leaves one penalty
independent of the pulse strength. -/
theorem translate (M : ADM) (b : Profile) (k : Patch → Vec) (p f : Profile)
    (r : ℝ) (u : Profile) (y : Patch) :
    integrand M b k p f r (u + r • slope M p f) y =
      scalar M b k p f r y -
        (u y - shift M (k y) y - M.C.A y * b y)^2 / (2 * M.C.A y) := by
  have h : shift M (fun i => k y i + r*grad f y i) y =
      shift M (k y) y + r*shift M (grad f y) y := by
    simp only [shift,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have pos : 0 < M.C.A y := by rw [M.time]; exact div_pos (M.lapse y) (M.volume y)
  unfold integrand
  rw [split,Pi.add_apply,Pi.smul_apply,smul_eq_mul,slope,h]
  change _ = ((b y + r*p y)^2 * M.C.A y + 2*((b y + r*p y) *
    shift M (fun i => k y i + r*grad f y i) y) +
      quadratic (M.C.D y) (fun i => k y i + r*grad f y i))/2 - _
  rw [h]
  field_simp
  ring

variable {E Q P W : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

def Quadratic (g : W → ℝ) := ∀ u w : W, ∃ a b c : ℝ,
  ∀ s : ℝ, g (u + s • w) = a + b*s + c*s^2

def action (L : Model E Q P W) (x : E) (u : W) :=
  L.pair (L.momentum x) u - L.lagrangian (L.position x,u)

variable {L : Model E Q P W} {x : E}

theorem critical (reg : Regular L x) (v : W) :
    HasDerivAt (fun s : ℝ => action L x (L.velocity x + s • v)) 0 0 := by
  have dh : HasDerivAt (fun s : ℝ => L.velocity x + s • v) v 0 := by
    simpa only [one_smul] using! ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add (L.velocity x)
  have du := (L.pair (L.momentum x)).hasFDerivAt.comp_hasDerivAt 0 dh
  have e : DifferentiableAt ℝ L.lagrangian (L.position x,L.velocity x + (0:ℝ) • v) := by
    rw [zero_smul,add_zero]; exact reg.dl
  have dl := e.hasFDerivAt.comp_hasDerivAt 0 ((hasDerivAt_const (0:ℝ) (L.position x)).prodMk dh)
  have h := du.sub dl
  rw [zero_smul,add_zero,← show variation L x =
    fderiv ℝ L.lagrangian (L.position x,L.velocity x) from rfl,reg.momentum,sub_self] at h
  exact h

theorem criticalValue {g : W → ℝ} (quad : Quadratic g) (u v : W)
    (left : ∀ w : W, HasDerivAt (fun s : ℝ => g (u + s • w)) 0 0)
    (right : ∀ w : W, HasDerivAt (fun s : ℝ => g (v + s • w)) 0 0) :
    g u = g v := by
  obtain ⟨a,b,c,h⟩ := quad u (v-u)
  have deriv (r : ℝ) : HasDerivAt (fun s : ℝ => g (u + (r+s) • (v-u)))
      (b + 2*c*r) 0 := by
    simp_rw [h]
    have d := (hasDerivAt_id' (0:ℝ)).const_add r
    convert ((d.const_mul b).const_add a).fun_add ((d.pow 2).const_mul c) using 1
    simp; ring
  have lo := deriv 0
  have hi := deriv 1
  simp only [zero_add,mul_zero,add_zero] at lo
  simp only [add_smul,one_smul,← add_assoc,add_sub_cancel,mul_one] at hi
  have z := lo.unique (left (v-u))
  have k := hi.unique (right (v-u))
  have a₀ := h 0
  have a₁ := h 1
  simp only [zero_smul,add_zero,one_smul,add_sub_cancel] at a₀ a₁
  linarith


/-- The momentum pairing and the Lagrangian are specified separately,
at every trial velocity. The lifts vary only the scalar data. -/
structure Sector (L : Model E Q P W) (x : E) where
  M : ADM
  b : Profile
  k : Patch → Vec
  speed : W →ₗ[ℝ] Profile
  lift : Profile → Profile → W
  vary : Profile → Profile → E
  work : W →ₗ[ℝ] ℝ
  gravity : W → ℝ
  quadratic : Quadratic gravity
  scalarLift : ∀ p f, Test p → Test f → speed (lift p f) = slope M p f
  noWork : ∀ p f, Test p → Test f → work (lift p f) = 0
  fixed : ∀ p f, Test p → Test f → ∀ u (s : ℝ), gravity (u + s • lift p f) = gravity u
  pairing : ∀ p f, Test p → Test f → ∀ (r : ℝ) (u : W),
    let h := fun y => (b y + r*p y) * speed u y
    Integrable h ∧ L.pair (L.momentum (x + r • vary p f)) u = work u + ∫ y, h y
  lagrangian : ∀ p f, Test p → Test f → ∀ (r : ℝ) (u : W),
    let h := fun y => matter M (fun i => k y i + r*grad f y i) (speed u y) y
    Integrable h ∧ L.lagrangian (L.position (x + r • vary p f),u) = gravity u + ∫ y, h y

variable (S : Sector L x) {p f : Profile}

theorem evaluate (hp : Test p) (hf : Test f) (r : ℝ) (u : W) :
    Integrable (integrand S.M S.b S.k p f r (S.speed u)) ∧
    action L (x + r • S.vary p f) u = S.work u - S.gravity u +
      ∫ y, integrand S.M S.b S.k p f r (S.speed u) y := by
  obtain ⟨i,wp⟩ := S.pairing p f hp hf r u
  obtain ⟨j,lp⟩ := S.lagrangian p f hp hf r u
  refine ⟨i.sub j, ?_⟩
  unfold integrand
  rw [action,wp,lp,integral_sub i j]
  ring

theorem integralQuadratic {g : W → Profile} (h : ∀ u, Integrable (g u))
    (point : ∀ y, Quadratic (fun u => g u y)) :
    Quadratic (fun u => ∫ y, g u y) := by
  intro u w
  let F := fun s : ℝ => g (u + s • w)
  let a := F 0
  let b := fun y => (F 1 y - F (-1) y)/2
  let c := fun y => (F 1 y + F (-1) y)/2 - F 0 y
  have ib : Integrable b := ((h _).sub (h _)).div_const 2
  have ic : Integrable c := (((h _).fun_add (h _)).div_const 2).sub (h _)
  refine ⟨∫ y, a y, ∫ y, b y, ∫ y, c y, fun t => ?_⟩
  have e : F t = fun y => a y + b y * t + c y * t^2 := by
    funext y
    obtain ⟨a',b',c',eq⟩ := point y u w
    simp only [a,b,c,F,eq]
    ring
  change (∫ y, F t y) = _
  rw [e,integral_add ((h _).fun_add (ib.mul_const t)) (ic.mul_const _),
    integral_add (h _) (ib.mul_const _),integral_mul_const,integral_mul_const]


include S in
theorem quadraticAction : Quadratic (action L x) := by
  have data (u : W) := evaluate S zeroTest zeroTest 0 u
  simp only [zero_smul,add_zero] at data
  have step := integralQuadratic (g := fun u => integrand S.M S.b S.k 0 0 0 (S.speed u))
    (fun u => (data u).1) (fun y u v => by
      let z := S.speed u y - shift S.M (S.k y) y
      let w := S.speed v y
      let a := S.M.C.A y
      refine ⟨integrand S.M S.b S.k 0 0 0 (S.speed u) y, S.b y*w - z*w/a, -w^2/(2*a),
        fun s => ?_⟩
      simp only [integrand,split,map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
        zero_mul,add_zero,w,z,a]
      ring)
  intro u v
  obtain ⟨a,b,c,h⟩ := S.quadratic u v
  obtain ⟨d,e,g,k⟩ := step u v
  refine ⟨S.work u-a+d,S.work v-b+e,g-c,fun t => ?_⟩
  dsimp only at k
  rw [(data _).2,h,k,map_add,map_smul,smul_eq_mul]
  ring


def change (p f : Profile) (r : ℝ) (u : W) : Profile :=
  fun y => integrand S.M S.b S.k p f r (S.speed (u + r • S.lift p f)) y -
    integrand S.M S.b S.k p f 0 (S.speed u) y

theorem changeValue (hp : Test p) (hf : Test f) (r : ℝ) (u : W) (y : Patch) :
    change S p f r u y = scalar S.M S.b S.k p f r y - scalar S.M S.b S.k p f 0 y := by
  have atZero := translate S.M S.b S.k p f 0 (S.speed u) y
  rw [zero_smul,add_zero] at atZero
  rw [change,map_add,map_smul,S.scalarLift p f hp hf,translate,atZero,sub_sub_sub_cancel_right]

theorem actionChange (hp : Test p) (hf : Test f) (r : ℝ) (u : W) :
    Integrable (change S p f r u) ∧
    action L (x + r • S.vary p f) (u + r • S.lift p f) =
      action L x u + ∫ y, change S p f r 0 y := by
  obtain ⟨i,h⟩ := evaluate S hp hf r (u + r • S.lift p f)
  obtain ⟨j,g⟩ := evaluate S hp hf 0 u
  rw [zero_smul,add_zero] at g
  have eq : change S p f r 0 = change S p f r u := by
    funext y
    rw [changeValue S hp hf,changeValue S hp hf r u]
  refine ⟨i.sub j, ?_⟩
  rw [h,g,eq]
  unfold change
  rw [integral_sub i j,map_add,map_smul,S.noWork p f hp hf,
    S.fixed p f hp hf,smul_zero,add_zero]
  ring

/-- The shifted velocity need not be assumed to solve the Legendre
equations. The stationary values agree even if the Hessian has a kernel. -/
theorem energyChange (hp : Test p) (hf : Test f) (r : ℝ)
    (base : Regular L x) (reg : Regular L (x + r • S.vary p f)) :
    energy L (x + r • S.vary p f) = energy L x + ∫ y, change S p f r 0 y := by
  let z := x + r • S.vary p f
  let v := L.velocity z - r • S.lift p f
  have eq : v + r • S.lift p f = L.velocity z := sub_add_cancel _ _
  have du (w : W) : HasDerivAt (fun s : ℝ => action L x (v + s • w)) 0 0 := by
    refine ((critical reg w).sub_const (∫ y, change S p f r 0 y)).congr_of_eventuallyEq ?_
    filter_upwards with s
    change action L x _ = action L z (L.velocity z + s • w) - _
    rw [← eq,add_right_comm v,(actionChange S hp hf r _).2,
      add_sub_cancel_right]
  have same := criticalValue (quadraticAction S) _ _ (critical base) du
  change action L z (L.velocity z) = action L x (L.velocity x) + _
  rw [← eq,same]
  exact (actionChange S hp hf r v).2

theorem central (hp : Test p) (hf : Test f) {r : ℝ} (hr : r ≠ 0)
    (base : Regular L x) (plus : Regular L (x + r • S.vary p f))
    (minus : Regular L (x + (-r) • S.vary p f)) :
    PulseLimit.difference (energy L) x (S.vary p f) r = form S.M.C p f := by
  have e : (fun y => change S p f r 0 y + change S p f (-r) 0 y) =
      fun y => r^2 * density S.M.C p f y := by
    funext y
    rw [changeValue S hp hf,changeValue S hp hf (-r),← cancel S.M S.b S.k p f r y]
    ring
  have h := congrArg (fun g : Profile => ∫ y, g y) e
  rw [integral_add (actionChange S hp hf r 0).1 (actionChange S hp hf (-r) 0).1,
    integral_const_mul] at h
  rw [PulseLimit.difference,energyChange S hp hf r base plus,
    energyChange S hp hf (-r) base minus,form,div_eq_iff (pow_ne_zero 2 hr)]
  linear_combination h

end Gravity.ScalarAction
