module
public import Gravity.ClockEinsteinEquation

/-! Lorentzian geometry of a history. Neither the generator nor
its momentum gradient appears in the definitions. The frame consists
of the future unit normal and the three spatial coordinate vectors. -/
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

namespace History
variable (Z : History E)

def frame : Index → Event → Event
  | none, y => Z.normal y.1 y.2
  | some i, _ => (0,dir i)

def diff : Index → (Event → ℝ) → Event → ℝ
  | none, F, y => Z.rate F y.1 y.2
  | some i, F, y => partialD i (fun x => F (y.1,x)) y.2

def structureCoeff : Index → Index → Index → Event → ℝ
  | none, some i, none, y => Z.tilt y.1 i y.2
  | none, some i, some j, y => Z.shear y.1 y.2 j i
  | some i, none, none, y => -Z.tilt y.1 i y.2
  | some i, none, some j, y => -Z.shear y.1 y.2 j i
  | _, _, _, _ => 0

def g (π : E →L[ℝ] Site) : Index → Index → Event → ℝ
  | none, none, _ => -1
  | some i, some j, y => Z.metricAt π y i j
  | _, _, _ => 0

def inv (π : E →L[ℝ] Site) : Index → Index → Event → ℝ
  | none, none, _ => -1
  | some i, some j, y => (Z.metricAt π y)⁻¹ i j
  | _, _, _ => 0

def bracket (π : E →L[ℝ] Site) (a b c : Index) (y : Event) :=
  ∑ j, Z.structureCoeff a b j y * Z.g π j c y

def lower (π : E →L[ℝ] Site) (a b c : Index) (y : Event) :=
  (Z.diff a (Z.g π b c) y + Z.diff b (Z.g π c a) y - Z.diff c (Z.g π a b) y -
    Z.bracket π b c a y + Z.bracket π c a b y + Z.bracket π a b c y) / 2

def connection (π : E →L[ℝ] Site) (a b c : Index) (y : Event) :=
  ∑ j, Z.inv π c j y * Z.lower π a b j y

def riemann (π : E →L[ℝ] Site) (a b c d : Index) (y : Event) :=
  Z.diff a (Z.connection π b c d) y - Z.diff b (Z.connection π a c d) y +
    ∑ e, (Z.connection π b c e y * Z.connection π a e d y -
      Z.connection π a c e y * Z.connection π b e d y -
      Z.structureCoeff a b e y * Z.connection π e c d y)

def ric (π : E →L[ℝ] Site) (a b : Index) (y : Event) :=
  ∑ k, Z.riemann π k b a k y

def contract (π : E →L[ℝ] Site) (M : Index → Index → Event → ℝ) (y : Event) :=
  ∑ i, ∑ j, Z.inv π i j y * M i j y

def source (π : E →L[ℝ] Site) (a b : Index) (y : Event) :=
  Z.diff a (Z.scalarAt π) y * Z.diff b (Z.scalarAt π) y

def second (π : E →L[ℝ] Site) (a b : Index) (y : Event) :=
  Z.diff a (Z.diff b (Z.scalarAt π)) y -
    ∑ k, Z.connection π a b k y * Z.diff k (Z.scalarAt π) y

def reversed (π : E →L[ℝ] Site) (M : Index → Index → Event → ℝ)
    (a b : Index) (y : Event) :=
  M a b y - Z.g π a b y * Z.contract π M y / 2

def EinsteinScalar (π : E →L[ℝ] Site) (κ Λ : ℝ) (y : Event) :=
  Z.contract π (Z.second π) y = 0 ∧
    ∀ a b, Z.reversed π (Z.ric π) a b y + Λ * Z.g π a b y =
      κ * Z.reversed π (Z.source π) a b y

end History
end Gravity.ClockRecursion.Space
