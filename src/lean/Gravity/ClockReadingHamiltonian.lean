module
public import Gravity.ClockReadingDivergence

/-! Hamiltonian velocities in weak canonical form. The same two-form
pairs a solution curve with every smooth variation of the physical
fields and momenta. No constraint is included in this definition. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockRecursion
open ClockKinetic Filter Topology Set MeasureTheory
open scoped ContDiff
open Jet (smooth adjoint partialGrad partialHess evaluate Triple Second)

namespace Reading
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
  {H : B → X → ℝ} {J : Prolongation B} {O : Set Patch}
  {N M : Patch → ℝ} {P Q R : Patch → X} {x : Patch}
open Potential (Site metric)
variable {π : B →L[ℝ] Site}

structure State (B : Type) [NormedAddCommGroup B] [NormedSpace ℝ B] where
  chart : Chart B
  P : Patch → X
  smooth : ContDiff ℝ ∞ P

namespace State
variable (z : State B)

def data := z.chart.b 0
def density (H : B → X → ℝ) (y : Patch) := H (z.data y) (z.P y)
def energy (H : B → X → ℝ) (N : Patch → ℝ) := ∫ y, N y * z.density H y

def momentumDensity (π : B →L[ℝ] Site) (y : Patch) (i : I) :=
  ∑ j, metric (π (z.data y)).1 i j * current (z.chart.g 0) z.P y j

def spatial (π : B →L[ℝ] Site) (Z : Patch → Patch) :=
  ∫ y, ∑ i, z.momentumDensity π y i * Z y i

def readings (J : Prolongation B) (H : B → X → ℝ) (O : Set Patch) :=
  z.chart.Reads J H O ∧ (∀ y ∈ O, z.P y ∈ z.chart.fiber y) ∧
    z.chart.momentumReading J H z.P O

variable {z : State B}

theorem constraint (a : z.readings J H O) (hx : x ∈ O) :
    z.momentumDensity π x = 0 := by
  have h := Chart.momentumConstraint z.smooth a.1 hx (a.2.1 x hx) a.2.2
  funext i
  simp [momentumDensity,h]

theorem spatialZero (a : z.readings J H O) {Z : Patch → Patch} (s : ∀ y ∉ O, Z y = 0) :
    z.spatial π Z = 0 := by
  have h (y) : ∑ i, z.momentumDensity π y i * Z y i = 0 := by
    by_cases hy : y ∈ O
    · simp [constraint (π := π) a hy]
    simp [s y hy]
  simp [spatial,h]

end State

abbrev Curve (B : Type) [NormedAddCommGroup B] [NormedSpace ℝ B] := ℝ → State B

def variation (z : State B) (f : Curve B) :=
  f 0 = z ∧ ContDiff ℝ ∞ (fun u : ℝ × Patch => (f u.1).data u.2) ∧
    ContDiff ℝ ∞ (fun u : ℝ × Patch => (f u.1).P u.2)

def fieldRate (π : B →L[ℝ] Site) (f : Curve B) (y : Patch) :=
  deriv (fun t => (π ((f t).data y)).1) 0

def momentumRate (f : Curve B) (y : Patch) := deriv (fun t => (f t).P y) 0

def symplectic (π : B →L[ℝ] Site) (f g : Curve B) :=
  ∫ y, ∑ i, (fieldRate π f y i * momentumRate g y i -
    momentumRate f y i * fieldRate π g y i)

theorem skew (π : B →L[ℝ] Site) (f g : Curve B) :
    symplectic π f g = -symplectic π g f := by
  rw [symplectic,symplectic,← integral_neg]
  apply integral_congr_ae
  filter_upwards with y
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- Only genuine field variations enter the weak Hamilton equations.
The spatial derivatives and the connection cannot vary independently. -/
def physical (π : B →L[ℝ] Site) (J : Prolongation B) (O : Set Patch) (z : State B) :=
  Potential.prolongs π J ∧
  ∀ y ∈ O, z.data y = J.op (fun x => (π (z.data x)).1) y ∧
    Potential.At (π ∘ z.data) (z.chart.g 0) y

def physicalPath (π : B →L[ℝ] Site) (J : Prolongation B) (O : Set Patch)
    (z : State B) (f : Curve B) :=
  variation z f ∧ ∀ᶠ t in 𝓝 0, physical π J O (f t)

def generates (π : B →L[ℝ] Site) (J : Prolongation B) (O : Set Patch)
    (z : State B) (F : State B → ℝ) (f : Curve B) :=
  physicalPath π J O z f ∧ ∀ g, physicalPath π J O z g →
    HasDerivAt (F ∘ g) (symplectic π f g) 0

theorem reciprocity {F G : State B → ℝ} {f g : Curve B} {z : State B}
    (a : generates π J O z F f) (b : generates π J O z G g)
    (h : ∀ᶠ t in 𝓝 0, G (f t) = 0) :
    HasDerivAt (F ∘ g) 0 0 := by
  have u : G ∘ f =ᶠ[𝓝 0] fun _ => 0 := h
  have e := (b.2 f a.1).unique ((hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq u)
  have t := a.2 g b.1
  rwa [skew,e,neg_zero] at t

end Reading
end Gravity.ClockRecursion
