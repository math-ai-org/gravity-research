module
public import Gravity.GraphTest

/-! The observation-grid limit of the double commutator, evaluated
after the density is recovered at each fixed grid. -/
noncomputable section
@[expose] public section
namespace Gravity.GraphLimit
open GraphDirections GraphNetwork GraphPeriodic GraphStencil GraphSites GraphTest
open GraphProtocol Filter
open TorusParseval (Torus)
open scoped Matrix.Norms.Operator
open scoped Topology

def sampleMetric (q : Torus → Space) (x : Torus) (n : ℕ) : Values (Node n) :=
  fun i => six (q (point n x i.1)) i.2

theorem exactSite {q : Torus → Space} (hq : ∀ x, (q x).IsSymm)
    (x : Torus) (n : ℕ) (i : Node n) :
    site (sampleMetric q x n) i = q (point n x i) := GraphSites.right (hq _)

def product (f h : Test) (x y : Torus) := (f y - f x) * (h y - h x)

def value (F : Stencil) (q : Torus → Space) (x : Torus) (f h : Test) (n : ℕ) :=
  1/2 * ∑ j, weight (mesh n) F (sampleMetric q x n) (zero n) j *
    product f h x (point n x j)

def edges (F : Stencil) (q : Torus → Space) (x : Torus) (f h : Test) (v : Z) (n : ℕ) :=
  F.c v (q x)⁻¹ * quotient f x v n * quotient h x v n +
  F.c v (q (near x (-v) (spacing n)))⁻¹ * quotient f x (-v) n * quotient h x (-v) n

variable {F : Stencil} {q : Torus → Space} {f h : Test} {x : Torus}

theorem split (F : Stencil) (hq : ∀ y, (q y).IsSymm) (x : Torus) (f h : Test) (n : ℕ) :
    value F q x f h n = 1/2 *
      (ambient (product f h x) x n + ∑ v ∈ F.D, edges F q x f h v n) := by
  unfold value
  rw [GraphNetwork.row _ _ _ _ (fun j => product f h x (point n x j))]
  congr 2
  apply Finset.sum_congr rfl
  intro v _
  have a : (mesh n).a = spacing n := rfl
  simp only [inverse,exactSite hq,origin,neighbor,edges,product,quotient,a,div_eq_mul_inv,
    ← inv_pow]
  ring

theorem edge (v : Z) (hv : v ∈ F.D) (g : Good F (q x)⁻¹)
    (m : ContinuousAt (fun y => (q y)⁻¹) x)
    (df : DifferentiableAt ℝ (localize f x) 0) (dh : DifferentiableAt ℝ (localize h x) 0) :
    Tendsto (edges F q x f h v) atTop
      (𝓝 (2 * (F.c v (q x)⁻¹ * slopeAt f x v * slopeAt h x v))) := by
  have t := ((g.1 v hv).2.continuousAt.tendsto.comp m.tendsto).comp (approach x (-v))
  have a := Information.edgeLimit (tendsto_const_nhds (x := F.c v (q x)⁻¹))
    (difference df v) (difference dh v)
  have b := Information.edgeLimit t (difference df (-v)) (difference dh (-v))
  simpa only [edges,Function.comp_def,minus,mul_neg,neg_mul,neg_neg,two_mul] using! a.add b

theorem limit (hq : ∀ y, (q y).IsSymm) (g : Good F (q x)⁻¹)
    (m : ContinuousAt (fun y => (q y)⁻¹) x) (cf : Continuous f) (ch : Continuous h)
    (df : DifferentiableAt ℝ (localize f x) 0) (dh : DifferentiableAt ℝ (localize h x) 0) :
    Tendsto (value F q x f h) atTop (𝓝 (contract (q x)⁻¹ (grad f x) (grad h x))) := by
  have a := vanish (f := product f h x) ((cf.sub continuous_const).mul (ch.sub continuous_const)) x
  have b := tendsto_finsetSum F.D fun v hv => edge v hv g m df dh
  have e := (a.add b).const_mul (1/2 : ℝ)
  rw [zero_add,← Finset.mul_sum,← mul_assoc,div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),
    one_mul,tensor g (hq x).inv] at e
  exact e.congr fun n => (split F hq x f h n).symm

def observe {n : ℕ} (s : Setting (Node n)) (x : Torus) (f h : Test)
    (ρ : GraphInterference.Output (Node n)) :=
  GraphHeat.response s.heatTime (GraphInterference.trace ρ)
    (f ∘ point n x) (h ∘ point n x) (zero n)

theorem identity {n : ℕ} {s : Setting (Node n)} {z : Pair (Axis (Node n))}
    (a : Ready (net (mesh n) F) s z) (e : z.1 = sampleMetric q x n) (f h : Test) :
    observe s x f h (output (net (mesh n) F) s z) = value F q x f h n := by
  rw [observe,commutator a,e]
  simp only [Function.comp_apply,origin,net,value,product,mul_assoc]

theorem refineObservation {s : ∀ n, Setting (Node n)}
    {z : ∀ n, Pair (Axis (Node n))}
    (a : ∀ᶠ n in atTop, Ready (net (mesh n) F) (s n) (z n) ∧
      (z n).1 = sampleMetric q x n)
    (hq : ∀ y, (q y).IsSymm) (g : Good F (q x)⁻¹)
    (m : ContinuousAt (fun y => (q y)⁻¹) x) (cf : Continuous f) (ch : Continuous h)
    (df : DifferentiableAt ℝ (localize f x) 0) (dh : DifferentiableAt ℝ (localize h x) 0) :
    Tendsto (fun n => observe (s n) x f h (output (net (mesh n) F) (s n) (z n))) atTop
      (𝓝 (contract (q x)⁻¹ (grad f x) (grad h x))) :=
  (limit hq g m cf ch df dh).congr' (a.mono fun _ u => (identity u.1 u.2 f h).symm)

end Gravity.GraphLimit
