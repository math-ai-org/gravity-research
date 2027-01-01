module
public import Gravity.ClockEinsteinSeparation

/-! A spacetime history of the measured fields. Times and spatial
coordinates are the coordinates before passage to the normal frame.
All derivatives below act on the actual history. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockRecursion.Space
open ClockKinetic Filter Topology Set MeasureTheory
open scoped ContDiff Matrix Matrix.Norms.Operator
open Potential
open Jet (smooth Triple Quad)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {π : E →L[ℝ] Site} {J : Prolongation E} {F : Potential.Normal.Polynomial}
  {H : E → X → ℝ} {Ω : Set E} {W : Set (E × X)}
  {O : Set Patch} {t : ℝ} {x : Patch}

abbrev Event := ℝ × Patch

structure History (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  state : ℝ → Reading.State E
  lapse : ℝ → Patch → ℝ
  shift : ℝ → Patch → Patch

namespace History
variable (Z : History E)

def data (a : Event) := (Z.state a.1).data a.2
def covector (a : Event) := (Z.state a.1).P a.2
def site (π : E →L[ℝ] Site) (a : Event) := π (Z.data a)
def vel (H : E → X → ℝ) (a : Event) := momentum (H (Z.data a)) (Z.covector a)
def metricAt (π : E →L[ℝ] Site) (a : Event) := metric (Z.site π a).1
def scalarAt (π : E →L[ℝ] Site) (a : Event) := (Z.site π a).1 6
def shapeAt (π : E →L[ℝ] Site) (H : E → X → ℝ) (a : Event) :=
  shape (Z.site π a).1 (Z.vel H a)
def normal (t : ℝ) (x : Patch) : Event :=
  (Z.lapse t x)⁻¹ • ((1:ℝ),-Z.shift t x)

def rate {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (f : Event → V)
    (t : ℝ) (x : Patch) := fderiv ℝ f (t,x) (Z.normal t x)

def line (t : ℝ) (x : Patch) (r : ℝ) : Event := (t,x) + r • Z.normal t x

def shear (t : ℝ) (x : Patch) : Mat := Matrix.of fun i j =>
  partialD j (fun y => Z.shift t y i) x / Z.lapse t x

def tilt (t : ℝ) (i : I) (x : Patch) := partialD i (Z.lapse t) x / Z.lapse t x

def observer (π : E →L[ℝ] Site) (H : E → X → ℝ) (t : ℝ) (x : Patch) : Observer where
  site := Z.site π (t,x)
  velocity := Z.vel H (t,x)
  bend := Z.rate (Z.vel H) t x
  shift := Z.shear t x
  accel := fun i => Z.tilt t i x
  da := fun j i => partialD j (Z.tilt t i) x
  slope := fun i => step i (fun y => Z.shapeAt π H (t,y)) x

def ratePair (t : ℝ) (x : Patch) (w : X) :=
  Z.lapse t x * Observer.pairing (Z.shear t x) (Z.covector (t,x)) (Z.rate Z.covector t x) w

def hamilton (π : E →L[ℝ] Site) (J : Prolongation E) (H : E → X → ℝ)
    (O : Set Patch) (t : ℝ) :=
  (∀ x ∈ O,
    Z.rate (Z.metricAt π) t x =
      (2:ℝ) • curvature (Z.vel H (t,x)) +
      (Z.shear t x)ᵀ * Z.metricAt π (t,x) + Z.metricAt π (t,x) * Z.shear t x ∧
    Z.rate (Z.scalarAt π) t x = Z.vel H (t,x) 6) ∧
  equation J H (Z.state t).data (Z.state t).P (Z.lapse t) O (Z.ratePair t)

structure Solution (π : E →L[ℝ] Site) (J : Prolongation E) (H : E → X → ℝ)
    (W : Set (E × X)) (O : Set Patch) (t : ℝ) : Prop where
  tests : Reading.tests π J H O (Z.state t)
  preserved : Reading.invariant π J H O (Z.state t)
  spatial : Reading.spatialAction π J H O (Z.state t)
  domain : ∀ x ∈ O, (Z.data (t,x),Z.covector (t,x)) ∈ W
  lapse : smooth (Z.lapse t)
  shift : ContDiff ℝ ∞ (Z.shift t)
  positive : ∀ x ∈ O, 0 < Z.lapse t x
  fields : ∀ x ∈ O, ContDiffAt ℝ ∞ Z.data (t,x)
  momenta : ∀ x ∈ O, ContDiffAt ℝ ∞ Z.covector (t,x)
  dynamics : Z.hamilton π J H O t

end History
end Gravity.ClockRecursion.Space
