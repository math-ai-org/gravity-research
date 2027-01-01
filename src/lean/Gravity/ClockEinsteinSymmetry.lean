module
public import Gravity.ClockEinsteinTest

/-! Symmetry of the spatial Ricci tensor follows from the measured
second jets and commuting derivatives of the log volume. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockRecursion.Space
open ClockKinetic Filter Topology Set MeasureTheory
open scoped ContDiff Matrix Matrix.Norms.Operator
open Potential
open Jet (smooth Triple Quad)
open Gravity.ClockRecursion.Potential.Normal (Γ ricci compatible gammaSym)
variable {f d : Patch → Site} {x : Patch} {p : Site}

theorem commuteAt {η : Patch → ℝ} (d : ContDiffAt ℝ ∞ η x) (i j : I) :
    partialD j (partialD i η) x = partialD i (partialD j η) x := by
  have m := (d.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have a (i j : I) : partialD j (partialD i η) x =
      fderiv ℝ (fderiv ℝ η) x (dir j) (dir i) := by
    unfold partialD
    rw [(m.hasFDerivAt.clm_apply (hasFDerivAt_const _ _)).fderiv]
    simp
  rw [a,a]
  exact d.isSymmSndFDerivAt (by simp) _ _

def exactTrace (p : Site) :=
  ∀ i j, (∑ k, Jet.christD (upper p.1) p.2.1.1 p.2.2.1 j k i k) =
    ∑ k, Jet.christD (upper p.1) p.2.1.1 p.2.2.1 i k j k

theorem honestTrace (a : Honest f) (h : (metric (f x).1).PosDef) : exactTrace (f x) := by
  have d (i j : I) : partialD j (partialD i (fun y => logVol (f y))) x =
      ∑ k, Jet.christD (upper (f x).1) (f x).2.1.1 (f x).2.2.1 j k i k := by
    have e : partialD i (fun y => logVol (f y)) =ᶠ[𝓝 x] fun y => ∑ k, Γ (f y) k i k := by
      filter_upwards [a.reg.continuous.continuousAt.eventually (near h)] with y hy
      exact trace a hy i
    have m (k) : DifferentiableAt ℝ (fun y => Γ (f y) k i k) x :=
      ((smoothΓ h k i k).differentiableAt (by simp)).comp x (a.reg.differentiable (by simp) x)
    rw [show partialD j (partialD i (fun y => logVol (f y))) x = _ from
      congrArg (fun L : Patch →L[ℝ] ℝ => L (dir j)) e.fderiv_eq]
    exact (sumOne m j).trans (Finset.sum_congr rfl fun k _ => connectionD a h j k i k)
  intro i j
  rw [← d,← d]
  exact commuteAt ((smoothLog h).comp x a.reg.contDiffAt) i j

namespace Observer
variable (z : Observer) (s : compatible z.site)
include s
theorem ricciSym (e : exactTrace z.site) : sym (ricci z.site) := by
  intro i j
  have v : (∑ k, ∑ l, Γ z.site k i l * Γ z.site l j k) =
      ∑ k, ∑ l, Γ z.site k j l * Γ z.site l i k := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have q (k) := z.dSym s k k i j
  unfold spatialD at q
  unfold Γ at v
  have t (k) := gammaSym s k i j
  unfold Γ at t
  simp only [ricci,Jet.curv,Finset.sum_add_distrib,Finset.sum_sub_distrib,q,t,v,e i j]

end Observer
end Gravity.ClockRecursion.Space
