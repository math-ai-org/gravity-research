module
public import Gravity.ClockEulerSite
public import Gravity.TorusSpatialOpen

/-! The two derivatives of Γ in the spatial Ricci tensor are
derivatives in the given coordinates, including under variation. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockRecursion.Space
open ClockKinetic Filter Topology Set MeasureTheory
open scoped ContDiff Matrix Matrix.Norms.Operator
open Potential
open Jet (smooth Triple Quad)
variable {f d : Patch → Site} {x : Patch} {p : Site}

open Gravity.ClockRecursion.Potential.Normal (Γ ricci compatible gammaSym)
theorem metricSym (u : X) : (metric u).IsSymm := by
  ext i j
  simp [metric,symmetric u j i]

theorem near (h : (metric p.1).PosDef) : ∀ᶠ z : Site in 𝓝 p, (metric z.1).PosDef := by
  have a : ContinuousAt (fun z : Site => metric z.1) p :=
    smoothMetric.continuous.continuousAt.comp continuousAt_fst
  filter_upwards [a.eventually (TorusSpatialOpen.stable h)] with z hz
  exact hz (metricSym z.1)

theorem openLine (h : (metric p.1).PosDef) (u : Site) :
    ∀ᶠ t : ℝ in 𝓝 0, (metric (p + t • u).1).PosDef := by
  have r : Continuous (fun t : ℝ => p + t • u) := by fun_prop
  exact (r.tendsto 0).eventually (by simpa using near h)

theorem smoothΓ (h : (metric p.1).PosDef) (a i j : I) :
    ContDiffAt ℝ ∞ (fun z : Site => Γ z a i j) p := by
  have r := (smoothUpper h).comp (f := Prod.fst) p contDiffAt_fst
  simp only [Function.comp_def] at r
  unfold Γ Jet.christ Jet.lower
  fun_prop

def dΓ (f d : Patch → Site) (a i j : I) :=
  delta (fun p => Γ p a i j) f d

variable (a : Honest f) (b : Honest d) (h : (metric (f x).1).PosDef)

include a h
theorem connectionD (l c i j : I) :
    partialD l (fun y => Γ (f y) c i j) x =
      Jet.christD (upper (f x).1) (f x).2.1.1 (f x).2.2.1 l c i j := by
  have s := a.atSite h
  have u (k : I) : HasDerivAt (fun t : ℝ => upper (f (x+t • dir l)).1 c k)
      (Jet.inverseD (upper (f x).1) (f x).2.1.1 l c k) 0 := by
    rw [← s.inverseD]
    exact line (F := fun y => upper (f y).1 c k) (f := id) (x := x)
      (s.upperDiff c k) (fun _ => dir l)
  have e := HasDerivAt.fun_sum (u := Finset.univ) fun k _ =>
    (u k).fun_mul (a.lower x l k i j)
  have r := line (f := id) (x := x) (F := fun y => Γ (f y) c i j)
    (((smoothΓ h c i j).differentiableAt (by simp)).comp x
      (a.reg.differentiable (by simp) x)) (fun _ => dir l)
  simp only [zero_smul,add_zero,Finset.sum_add_distrib] at e
  rw [Jet.christD,add_comm]
  exact r.unique e

include b
theorem variedD (l c i j : I) :
    HasDerivAt (fun t : ℝ =>
      let z := f x + t • d x
      Jet.christD (upper z.1) z.2.1.1 z.2.2.1 l c i j)
      (partialD l (dΓ f d c i j) x) 0 := by
  apply (commute (smoothΓ h c i j) (a.reg.differentiable (by simp) x)
    (b.reg.differentiable (by simp) x) l).congr_of_eventuallyEq
  filter_upwards [openLine h (d x)] with t ht
  exact (connectionD (x := x) (a.linear b t) ht l c i j).symm

end Gravity.ClockRecursion.Space
