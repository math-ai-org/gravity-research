module
public import Gravity.TorusMetricVariation

/-! Coordinate derivatives on the periodic spacetime. The spatial
basis includes the factor 1/48 used by the Fourier generator. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusPartial
open TorusParseval TorusRegularPath TorusGenerator TorusShift
open HarmonicJets (Index)
open TorusWave (Axis)
open ScalarLocalization (Patch)
open scoped ContDiff Topology

abbrev Event := ℝ × Torus
def origin (p : Event) : SpaceTime := (p.1,0)
def shift (p : Event) (u : SpaceTime) : Event := (u.1,p.2 + displacement u.2)
def unit : Index → SpaceTime := Fin.cases (1,0) (fun j => (0,axis j))

theorem center (p : Event) : shift p (origin p) = p := by
  simp [shift,origin,show displacement 0 = 0 from rfl]

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {p : Event} {f : Event → E}

def smooth (f : Event → E) (p : Event) := ContDiffAt ℝ ∞ (f ∘ shift p) (origin p)

def diff (i : Index) (f : Event → E) (p : Event) :=
  fderiv ℝ (f ∘ shift p) (origin p) (unit i)

theorem smooth.comp {g : E → F} (a : smooth f p) (b : ContDiffAt ℝ ∞ g (f p)) :
    smooth (fun q => g (f q)) p := by
  rw [← center p] at b
  exact b.comp (f := f ∘ shift p) (origin p) a

theorem chain {g : E → F} (a : smooth f p) (b : DifferentiableAt ℝ g (f p)) (i : Index) :
    diff i (fun q => g (f q)) p = fderiv ℝ g (f p) (diff i f p) := by
  have d : DifferentiableAt ℝ g ((f ∘ shift p) (origin p)) := by
    simpa only [Function.comp_apply,center] using b
  have e := fderiv_comp (origin p) d ((show ContDiffAt ℝ ∞ _ _ from a).differentiableAt (by simp))
  have u := DFunLike.congr_fun e (unit i)
  simp only [Function.comp_apply,center,ContinuousLinearMap.comp_apply] at u
  exact u

theorem translated (f : Event → E) (p : Event) (u : SpaceTime) (i : Index) :
    diff i f (shift p u) = fderiv ℝ (f ∘ shift p) u (unit i) := by
  let v : SpaceTime := (0,u.2)
  have e : f ∘ shift (shift p u) = fun a => (f ∘ shift p) (a + v) := by
    funext a
    simp only [Function.comp_apply,shift,v,Prod.fst_add,Prod.snd_add,add_zero,add_assoc]
    rw [add_comm a.2]
    rfl
  have o : origin (shift p u) + v = u := by simp [origin,shift,v]
  rw [diff,e,fderiv_comp_add_right,o]

theorem smooth.diff (a : smooth f p) (i : Index) : smooth (TorusPartial.diff i f) p := by
  unfold smooth at *
  have e : TorusPartial.diff i f ∘ shift p =
      fun u => fderiv ℝ (f ∘ shift p) u (unit i) := funext fun u => translated f p u i
  rw [e]
  exact (a.fderiv_right (by simp)).clm_apply contDiffAt_const

theorem commute (a : smooth f p) (i j : Index) :
    diff i (diff j f) p = diff j (diff i f) p := by
  have u (i j : Index) : diff i (diff j f) p =
      fderiv ℝ (fderiv ℝ (f ∘ shift p)) (origin p) (unit i) (unit j) := by
    have e : diff j f ∘ shift p =
        fun u => fderiv ℝ (f ∘ shift p) u (unit j) := funext fun u => translated f p u j
    have h := ((show ContDiffAt ℝ ∞ _ _ from a).fderiv_right (m := ∞)
      (by simp)).differentiableAt (by simp)
    have m := (ContinuousLinearMap.apply ℝ E (unit j)).hasFDerivAt.comp (origin p) h.hasFDerivAt
    rw [diff,e]
    exact DFunLike.congr_fun m.fderiv (unit i)
  rw [u,u]
  exact (show ContDiffAt ℝ ∞ _ _ from a).isSymmSndFDerivAt (by simp) _ _


def atTime (p : Event) : Index → ℝ := Fin.cases p.1 (fun _ => 0)

def line (p : Event) (i : Index) : ℝ → Event :=
  Fin.cases (fun t => (t,p.2)) (fun j r => (p.1,p.2 + displacement (r • axis j))) i

theorem initial (p : Event) (i : Index) : line p i (atTime p i) = p := by
  cases i using Fin.cases <;> simp [line,atTime,show displacement 0 = 0 from rfl]

theorem along (a : smooth f p) (i : Index) :
    HasDerivAt (fun r => f (line p i r)) (diff i f p) (atTime p i) := by
  have k := ((show ContDiffAt ℝ ∞ _ _ from a).differentiableAt (by simp)).hasFDerivAt
  cases i using Fin.cases with
  | zero =>
    have t := k.comp_hasDerivAt p.1
      ((hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 (0:Patch)))
    change HasDerivAt (fun r => f (r,p.2)) _ p.1
    simp only [Function.comp_def,shift,show displacement 0 = 0 from rfl,add_zero] at t
    exact t
  | succ i =>
    have t : HasDerivAt (fun r : ℝ => (p.1,r • axis i)) (0,axis i) 0 := by
      simpa using (hasDerivAt_const (0:ℝ) p.1).prodMk ((hasDerivAt_id' (0:ℝ)).smul_const (axis i))
    exact k.comp_hasDerivAt_of_eq 0 t (by simp [origin])

theorem diffAlong (a : smooth f p) (i : Index) :
    diff i f p = deriv (fun r => f (line p i r)) (atTime p i) := (along a i).deriv.symm

theorem lineTime (p : Event) (i : Index) : Continuous fun r => (line p i r).1 := by
  cases i using Fin.cases
  · exact continuous_id
  · exact continuous_const

theorem smooth.clm (a : smooth f p) (L : E →L[ℝ] F) : smooth (fun q => L (f q)) p :=
  a.comp L.contDiff.contDiffAt

theorem apply (a : smooth f p) (L : E →L[ℝ] F) (i : Index) :
    diff i (fun q => L (f q)) p = L (diff i f p) := by
  rw [chain a L.differentiableAt,L.fderiv]
end Gravity.TorusPartial
