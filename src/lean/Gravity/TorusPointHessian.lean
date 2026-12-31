module
public import Gravity.TorusDifferentiation

/-! Compute the derivative-derivative blocks of the local Hessian.
Changing a derivative slot leaves the tetrad fixed. The field slot
is retained separately. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusPointHessian
open TorusFrame TorusCoordinates TorusLocal TorusWave TorusGraph
open HarmonicDensity
open scoped ContDiff Topology

abbrev Column := Option Axis

def index : Column → Slot
  | none => none
  | some i => d i

def number : Column → Fin 4
  | none => 0
  | some i => i.succ

def cov (e : Tetrad) (i : Column) : HarmonicJets.Vec := fun a => e.E a (number i)

def differential (e : Tetrad) : Point →ₗ[ℝ] Data :=
  (∑ i : Axis, ((direction (cov e (some i))).comp (frame e).forward).comp
    (LinearMap.proj (d i))) +
    ((direction (cov e none)).comp (frame e).forward).comp (LinearMap.proj none)

theorem value (e : Tetrad) (x : Point) :
    differential e x =
      (∑ i : Axis, direction (cov e (some i)) ((frame e).forward (x (d i)))) +
        direction (cov e none) ((frame e).forward (x none)) := by
  simp only [differential,LinearMap.add_apply,LinearMap.sum_apply,LinearMap.comp_apply,
    LinearMap.proj_apply]

theorem single (e : Tetrad) (i : Column) (u : Components) :
    differential e (Pi.single (index i) u) =
    direction (cov e i) ((frame e).forward u) := by
  rw [value]
  cases i with
  | none => simp [index,d]
  | some i =>
    rw [Finset.sum_eq_single i]
    · simp [index,d]
    · intro j _ ne
      simp [index,d,ne]
    · simp

def crossTerm (B : ℝ) (e : Tetrad) (x y : Point) :=
  let F := form B |e.R.det|
  F (differential e x) (differential e y) + F (differential e y) (differential e x)

theorem expansion (B : ℝ) (e : Tetrad) (x y : Point) (r : ℝ) :
    TorusLocal.density B e (x + r • y) = TorusLocal.density B e x +
      r * crossTerm B e x y + r^2 * TorusLocal.density B e y := by
  have a (p : Point) : TorusLocal.density B e p =
      HarmonicDensity.density B |e.R.det| (differential e p) := by rw [value]; rfl
  simp only [a,HarmonicDensity.density,crossTerm,map_add,map_smul,
    LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
  ring

variable {B : ℝ} {E : Components → Tetrad} {x u v : Point}

theorem first (df : DifferentiableAt ℝ (integrand B E) x) (hv : v (some none) = 0) :
    fderiv ℝ (integrand B E) x v = crossTerm B (E (x (some none))) x v := by
  let e := E (x (some none))
  have dc : HasDerivAt (fun r : ℝ => x + r • v) v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x
  have h : HasFDerivAt (integrand B E) (fderiv ℝ (integrand B E) x) (x + (0:ℝ) • v) := by
    simpa using df.hasFDerivAt
  have eq : (integrand B E ∘ fun r : ℝ => x + r • v) =
      fun r => TorusLocal.density B e x + r * crossTerm B e x v +
        r^2 * TorusLocal.density B e v := by
    funext r
    simp only [Function.comp_apply,integrand,Pi.add_apply,Pi.smul_apply,hv,smul_zero,add_zero]
    exact expansion _ _ _ _ _
  have p := h.comp_hasDerivAt 0 dc
  rw [eq] at p
  have a := hasDerivAt_id' (0:ℝ)
  have b := ((a.mul_const (crossTerm B e x v)).const_add (TorusLocal.density B e x)).add
    ((a.pow 2).mul_const (TorusLocal.density B e v))
  simpa using p.unique b

theorem second (df : ContDiffAt ℝ 2 (integrand B E) x)
    (hu : u (some none) = 0) (hv : v (some none) = 0) :
    fderiv ℝ (fderiv ℝ (integrand B E)) x u v =
      crossTerm B (E (x (some none))) u v := by
  let e := E (x (some none))
  have dc : HasDerivAt (fun r : ℝ => x + r • u) u 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const u).const_add x
  have a : ContDiffAt ℝ 1 (fderiv ℝ (integrand B E)) x := df.fderiv_right (by norm_num)
  have h : HasFDerivAt (fderiv ℝ (integrand B E)) (fderiv ℝ (fderiv ℝ (integrand B E)) x)
      (x + (0:ℝ) • u) := by simpa using (a.differentiableAt one_ne_zero).hasFDerivAt
  have p := (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt 0
    (h.comp_hasDerivAt 0 dc)
  have c : Filter.Tendsto (fun t : ℝ => x + t • u) (𝓝 0) (𝓝 x) := by
    simpa using dc.continuousAt.tendsto
  have lin : HasDerivAt (fun r : ℝ => crossTerm B e x v + r * crossTerm B e u v)
      (crossTerm B e u v) 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).mul_const (crossTerm B e u v)).const_add (crossTerm B e x v)
  refine p.unique (lin.congr_of_eventuallyEq ?_)
  filter_upwards [c.eventually (df.eventually (by norm_num))] with r hr
  change fderiv ℝ (integrand B E) (x + r • u) v = _
  rw [first (hr.differentiableAt (by norm_num)) hv]
  simp only [Pi.add_apply,Pi.smul_apply,hu,smul_zero,add_zero,e,crossTerm,map_add,map_smul,
    LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
  ring


theorem derivativeBlock (df : ContDiffAt ℝ 2 (integrand B E) x)
    (i j : Column) (a b : Components) :
    fderiv ℝ (fderiv ℝ (integrand B E)) x (Pi.single (index j) a) (Pi.single (index i) b) =
      let e := E (x (some none))
      HarmonicCone.block B |e.R.det| (cov e i) (cov e j) ((frame e).forward a) ((frame e).forward b) := by
  have n (k : Column) (u : Components) :
      (Pi.single (index k) u : Point) (some none) = 0 := by cases k <;> simp [index,d]
  rw [second df (n _ _) (n _ _),crossTerm,single,single]
  rfl

end Gravity.TorusPointHessian
