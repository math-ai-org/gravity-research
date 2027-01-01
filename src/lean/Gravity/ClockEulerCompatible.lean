module
public import Gravity.ClockEulerRicci

/-! Covariant constancy of the weight-one inverse metric on a slice. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockRecursion.Space
open ClockKinetic Filter Topology Set MeasureTheory
open scoped ContDiff Matrix Matrix.Norms.Operator
open Potential
open Jet (smooth Triple Quad)
open Gravity.ClockRecursion.Potential.Normal (Γ ricci compatible gammaSym)
variable {f d : Patch → Site} {x : Patch} {p : Site}
variable (a : Honest f) (b : Honest d) (h : (metric (f x).1).PosDef)

def mass (p : Site) (i j : I) := volumeAt p.1 * upper p.1 i j

def drift (M : Matrix3) (C : Triple) (l i j : I) :=
  ∑ k, (C k l k * M i j - C i l k * M k j - C j l k * M i k)

theorem massSym (p : Site) : sym (mass p) := by
  intro i j
  rw [mass,mass,upperSym p.1 i j]

theorem traceΓ {A : Matrix3} (s : sym A) {G : Triple} (g : ∀ l, sym (G l)) (l : I) :
    (∑ k, Jet.christ A G k l k) = tr A (G l) := by
  have m (a b) := s a b
  have n (a b c) := g a b c
  simp only [tr,Jet.christ,Jet.lower,Fin.sum_univ_three,m,n]
  ring

theorem compatibleUpper {A : Matrix3} (s : sym A) {G : Triple} (g : ∀ l, sym (G l)) (l i j : I) :
    (∑ k, (Jet.christ A G i l k * A k j + Jet.christ A G j l k * A i k)) =
      -Jet.inverseD A G l i j := by
  have e (a b) := s a b
  have t (a b c) := g a b c
  simp only [Jet.christ,Jet.lower,Jet.inverseD,Fin.sum_univ_three,e,t]
  ring

theorem driftFormula (c : compatible p) (l i j : I) :
    drift (mass p) (Γ p) l i j = volumeAt p.1 *
      (tr (upper p.1) (p.2.1.1 l) * upper p.1 i j +
        Jet.inverseD (upper p.1) p.2.1.1 l i j) := by
  have t := compatibleUpper (upperSym p.1) c.1 l i j
  simp only [Finset.sum_add_distrib] at t
  simp only [drift,mass,Γ,Finset.sum_sub_distrib,mul_left_comm _ (volumeAt p.1),
    ← Finset.sum_mul,← Finset.mul_sum]
  rw [traceΓ (upperSym p.1) c.1]
  linear_combination -volumeAt p.1 * t

include a h
theorem massD (l i j : I) :
    partialD l (fun y => mass (f y) i j) x = drift (mass (f x)) (Γ (f x)) l i j := by
  have r := a.atSite h
  simp only [mass,productAt r.radiusDiff (r.upperDiff i j),r.radiusD,r.inverseD,
    driftFormula (a.compatible x)]
  ring

theorem massDiff (i j : I) : DifferentiableAt ℝ (fun y => mass (f y) i j) x :=
  (a.atSite h).radiusDiff.fun_mul ((a.atSite h).upperDiff i j)

end Gravity.ClockRecursion.Space
