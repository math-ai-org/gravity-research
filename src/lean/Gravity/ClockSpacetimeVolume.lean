module
public import Gravity.ClockSpacetimeCommutation

/-! Log-volume derivatives of the history in both frame directions. -/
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
variable {Z : History E} (a : Z.Solution π J H W O t) (hx : x ∈ O)

open Gravity.ClockRecursion.Potential.Normal (Γ)
variable (r : ∀ᶠ u in 𝓝 t, Z.Solution π J H W O u)
variable (m : Model π F H Ω W)
namespace Solution
include hx r

omit r in
include a in
theorem logSmooth :
    ContDiffAt ℝ ∞ (fun y => logVol (Z.site π y)) (t,x) :=
  (smoothLog (a.honestSite hx).2.2).comp (t,x) (π.contDiff.contDiffAt.comp (t,x) (a.fields x hx))

omit r in
include a in
theorem spatialLog (i : I) :
    partialD i (fun y => logVol (Z.site π (t,y))) x = (Z.observer π H t x).logD i := by
  have e : (fun y => logVol (Z.site π (t,y))) =ᶠ[𝓝 x]
      fun y => logVol (Space.fields π (Z.state t).data y) := by
    filter_upwards [a.openPatch.mem_nhds hx] with y hy
    rw [a.contact y hy]
  have g := honest π ((Z.state t).chart.smooth 0)
  have p : (metric (Space.fields π (Z.state t).data x).1).PosDef :=
    (a.contact x hx).symm ▸ (a.honestSite hx).2.2
  have b := trace (f := Space.fields π (Z.state t).data) g p i
  rw [a.contact x hx] at b
  exact (congrArg (fun L : Patch →L[ℝ] ℝ => L (dir i)) e.fderiv_eq).trans b

omit r in
include a in
theorem normalLog :
    Z.rate (fun y => logVol (Z.site π y)) t x =
      (Z.observer π H t x).W.trace + (Z.shear t x).trace := by
  let z := Z.observer π H t x
  have q0 : (Z.metricAt π ∘ Z.line t x) 0 = z.q := by
    simp [line,z,observer,Observer.q,metricAt]
  have u := Z.lineD ((a.metricRegular hx).differentiableAt (by simp))
  rw [(a.dynamics.1 x hx).1] at u
  have p : z.q.PosDef := (a.honestSite hx).2.2
  have v := z.pathVolume p q0 u
  have g := (volPos (p := z.site) p).ne'
  have e := v.log (by rw [q0]; exact g)
  rw [q0] at e
  change HasDerivAt _ (_ / volumeAt z.site.1) 0 at e
  rw [mul_div_cancel_left₀ _ g] at e
  exact (Z.lineD ((a.logSmooth hx).differentiableAt (by simp))).unique e

theorem traceConnection (j : I) :
    (∑ i, Z.diff none (Z.connection π (some i) (some j) (some i)) (t,x)) =
      Z.rate (fun y => fderiv ℝ (fun p => logVol (Z.site π p)) y (0,dir j)) t x := by
  let F (i : I) (y : Event) := Γ (Z.site π y) i j i
  have c (i) : DifferentiableAt ℝ (F i) (t,x) :=
    ((smoothΓ (r.self_of_nhds.honestSite hx).2.2 i j i).comp (t,x)
      (π.contDiff.contDiffAt.comp (t,x) (r.self_of_nhds.fields x hx))).differentiableAt (by simp)
  have l (i) : Z.diff none (Z.connection π (some i) (some j) (some i)) (t,x) =
      Z.rate (F i) t x := by
    refine transfer hx r none (some i) (some j) (some i) (L := F i) ?_
    intro s y v h
    rw [(Z.observer π H s y).intrinsic (v.honestSite h).1]
    exact Potential.Normal.gammaSym (v.honestSite h).1 i i j
  have e : (fun y => fderiv ℝ (fun p => logVol (Z.site π p)) y (0,dir j)) =ᶠ[𝓝 (t,x)]
      fun y => ∑ i, F i y := by
    filter_upwards [nearSolution hx r] with y h
    exact (restrictD ((h.1.logSmooth h.2).differentiableAt (by simp)) j).symm.trans
      (h.1.spatialLog h.2 j)
  simp only [l,rate,e.fderiv_eq]
  have w := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => Z.lineD (c i)
  exact w.unique (Z.lineD (F := fun y => ∑ i, F i y) (t := t) (x := x)
    (DifferentiableAt.fun_sum fun i _ => c i))

end Solution
end History
end Gravity.ClockRecursion.Space
