module
public import Gravity.ClockSpacetimeMetric

/-! To differentiate the frame coefficients we use equality on
a neighborhood, including at nearby times. -/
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

theorem diffCongr {F G : Event → ℝ} (Z : History E) (i : Index)
    (e : F =ᶠ[𝓝 (t,x)] G) : Z.diff i F (t,x) = Z.diff i G (t,x) := by
  cases i with
  | none => simp only [diff,rate,e.fderiv_eq]
  | some k =>
    have b : ContinuousAt (fun y => (t,y)) x := continuousAt_const.prodMk_nhds continuousAt_id
    have c : (fun y => F (t,y)) =ᶠ[𝓝 x] fun y => G (t,y) := b.eventually e
    simp only [diff,partialD,c.fderiv_eq]

theorem nearSolution (hx : x ∈ O) (r : ∀ᶠ u in 𝓝 t, Z.Solution π J H W O u) :
    ∀ᶠ y : Event in 𝓝 (t,x), Z.Solution π J H W O y.1 ∧ y.2 ∈ O := by
  exact (continuousAt_fst.eventually r).and
    (continuousAt_snd.eventually (r.self_of_nhds.openPatch.eventually_mem hx))

namespace Solution
include a hx
theorem component (i j k l : Index) :
    Z.riemann π i j k l (t,x) =
      (Z.observer π H t x).component i j k l
        (Z.diff i (Z.connection π j k l) (t,x))
        (Z.diff j (Z.connection π i k l) (t,x)) := by
  simp only [riemann,a.connect hx,bracketEq Z π H,Observer.component]

omit a in
include r in
theorem transfer (i j k l : Index) {L : Event → ℝ}
    (e : ∀ u y, Z.Solution π J H W O u → y ∈ O → (Z.observer π H u y).omega j k l = L (u,y)) :
    Z.diff i (Z.connection π j k l) (t,x) = Z.diff i L (t,x) := by
  apply Z.diffCongr
  filter_upwards [nearSolution hx r] with y h
  exact (h.1.connect h.2 j k l).trans (e _ _ h.1 h.2)

omit a in
include r in
theorem scalarTransfer (i j : Index) {L : Event → ℝ}
    (e : ∀ u y, (Z.observer π H u y).gradient j = L (u,y)) :
    Z.diff i (Z.diff j (Z.scalarAt π)) (t,x) = Z.diff i L (t,x) := by
  apply Z.diffCongr
  filter_upwards [nearSolution hx r] with y h
  exact (h.1.gradient h.2 j).trans (e _ _)

end Solution
end History
end Gravity.ClockRecursion.Space
