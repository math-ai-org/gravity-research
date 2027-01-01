module
public import Gravity.ClockClassification
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Coordinate constraints for analytic data in an orthonormal frame.
The chart stores contravariant frame components and momenta in that
frame. The connection must agree with the metric, including off centre. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockKinetic
open MeasureTheory Filter Topology Set
open scoped ContDiff

namespace Chart
variable (q : Chart)

abbrev Metric := Patch → Matrix I I ℝ

def upper (x : Patch) : Matrix I I ℝ :=
  Matrix.of fun i j => ∑ k, q.frame i k x * q.frame j k x

def connection (g : Metric) (k i j : I) (x : Patch) :=
  (∑ l, q.upper x k l *
    (partialD i (fun y => g y l j) x + partialD j (fun y => g y l i) x -
      partialD l (fun y => g y i j) x)) / 2

def ricci (x : Patch) (i j : I) :=
  ∑ k, (partialD k (q.gamma k i j) x - partialD j (q.gamma k i k) x +
    ∑ l, (q.gamma k i j x * q.gamma l k l x - q.gamma k i l x * q.gamma l j k x))

def scalar (x : Patch) := ∑ i, ∑ j, q.upper x i j * q.ricci x i j

def laplacian (φ : Patch → ℝ) (x : Patch) :=
  ∑ i, ∑ j, q.upper x i j * (partialD j (partialD i φ) x -
    ∑ k, q.gamma k i j x * partialD k φ x)

def raised (φ : Patch → ℝ) (x : Patch) (i : I) := ∑ j, q.upper x i j * partialD j φ x

def tensor (i j : I) (x : Patch) :=
  ∑ a, ∑ b, q.frame i a x * q.frame j b x * q.mom x (slot a b)

def div (x : Patch) (i : I) :=
  ∑ j, (partialD j (q.tensor i j) x + ∑ k,
    (q.gamma i j k x * q.tensor k j x + q.gamma j j k x * q.tensor i k x))

def constraints (φ : Patch → ℝ) (f : X → ℝ) (b c e U : ℝ) (x : Patch) :=
  f (q.mom x) - b*q.scalar x - e*q.laplacian φ x -
    c*(∑ i, q.grad x i ^ 2) + U = 0 ∧
  ∀ i, 2*q.div x i = q.mom x 6 * q.raised φ x i

def geometric (g : Metric) (φ : Patch → ℝ) (x : Patch) :=
  (∀ i j, g x i j = g x j i) ∧ (g x * q.upper x = 1) ∧
  0 < q.density x ∧ q.density x ^ 2 = (g x).det ∧
  (∀ k i j, q.gamma k i j x = q.connection g k i j x) ∧
  (∀ i, q.grad x i = ∑ j, q.frame j i x * partialD j φ x)

def analytic (g : Metric) (φ : Patch → ℝ) (x : Patch) :=
  AnalyticAt ℝ φ x ∧ AnalyticAt ℝ q.mom x ∧ AnalyticAt ℝ q.density x ∧
  (∀ i j, AnalyticAt ℝ (fun y => g y i j) x) ∧
  (∀ i j, AnalyticAt ℝ (q.frame i j) x) ∧
  (∀ i j k, AnalyticAt ℝ (q.gamma i j k) x) ∧
  (∀ i, AnalyticAt ℝ (fun y => q.grad y i) x)

def solution (Ω : Set X) (f : X → ℝ) (b c e U : ℝ) :=
  ∃ (g : Metric) (φ : Patch → ℝ), ∀ x ∈ q.patch, q.mom x ∈ Ω ∧ q.analytic g φ x ∧
    q.geometric g φ x ∧ q.constraints φ f b c e U x

theorem regular {Ω : Set X} {f : X → ℝ} {b c e U : ℝ} (sol : q.solution Ω f b c e U) :
    q.smooth ∧ q.center ∈ Ω := by
  obtain ⟨g,φ,h⟩ := sol
  obtain ⟨m,⟨_,p,d,_,r,a,u⟩,_⟩ := h q.origin q.inside
  exact ⟨⟨d.contDiffAt,fun i j => (r i j).contDiffAt,fun i j k => (a i j k).contDiffAt,
    p.contDiffAt,fun i => (u i).contDiffAt⟩,m⟩

end Chart
end Gravity.ClockKinetic
