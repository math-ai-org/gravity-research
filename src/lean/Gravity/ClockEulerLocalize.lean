module
public import Gravity.ClockEulerLinear

/-! The local Hamilton equation is tested against arbitrary compact
configuration changes. No pointwise stress is assumed. -/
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
variable {N : Patch → ℝ} (n : smooth N)
variable {η : Patch → ℝ} {O : Set Patch} (k : test O η) (w : X)
variable {B U : ℝ} {P : Patch → X}

theorem localProduct {A : Patch → ℝ} (r : ∀ y ∈ O, ContinuousAt A y)
    (t : test O η) : Continuous (fun y => η y * A y) := by
  refine continuous_iff_continuousAt.mpr fun y => ?_
  by_cases hy : y ∈ O
  · exact t.1.continuous.continuousAt.mul (r y hy)
  apply (continuousAt_const (y := (0:ℝ))).congr
  filter_upwards [t.2.2 y hy] with z hz
  simp [hz]

theorem localZero {A : Patch → ℝ} (o : IsOpen O) (r : ∀ y ∈ O, ContinuousAt A y)
    (v : ∀ η, test O η → (∫ y, η y * A y) = 0) (hx : x ∈ O) : A x = 0 := by
  obtain ⟨c,s,h,e,l⟩ := SpinSymbol.cutoff (K := {x}) isCompact_singleton o
    (singleton_subset_iff.mpr hx)
  have u : c x * A x = 0 := by
    refine ScalarLocalization.localize (μ := volume) (localProduct r (η := c) ⟨s,h,l⟩) ?_ x
    intro ζ a _
    have t : test O (fun y => ζ y ^ 2 * c y) := by
      refine ⟨(a.pow 2).mul s,h.mul_left,?_⟩
      intro y hy
      filter_upwards [l y hy] with z hz
      simp [hz]
    simpa only [mul_assoc] using v _ t
  simpa [(e x rfl).self_of_nhds] using u

def regular (B U : ℝ) (f : Patch → Site) (P : Patch → X) (N : Patch → ℝ) (O : Set Patch) :=
  ∀ η, test O η → ∀ w, ∀ y ∈ O, ContinuousAt (variation B U f (probe η w) P N) y

variable (pos : ∀ y ∈ O, (metric (f y).1).PosDef) (o : IsOpen O) (hx : x ∈ O)
include a n pos o hx
theorem reactionContinuous (r : regular B U f P N O) :
    ContinuousAt (fun y => reaction B U (f y) (P y) N y w) x := by
  obtain ⟨c,s,t,e,l⟩ := SpinSymbol.cutoff (K := {x}) isCompact_singleton o
    (singleton_subset_iff.mpr hx)
  have v : test O c := ⟨s,t,l⟩
  have g := compactRegular a (probeGenuine v w) (pos x hx) n
  have u {F : I → Patch → ℝ} (z : ∀ i, ContDiffAt ℝ ∞ (F i) x) :
      ContinuousAt (div F) x :=
    (ContDiffAt.sum (n := ∞) (s := Finset.univ) fun i _ =>
      ((z i).fderiv_right (m := ∞) (by simp)).clm_apply
        (contDiffAt_const (c := dir i))).continuousAt
  apply (((r _ v w x hx).add (continuousAt_const (y := B) |>.mul
    (u (F := surface f (probe c w) N) fun i => (g i).1))).sub
    (u (F := flow f (probe c w) N) fun i => (g i).2)).congr
  filter_upwards [e x rfl] with y hy
  simp only [Pi.sub_apply,Pi.add_apply,Pi.mul_apply,variationValue a n v w B U pos P,hy,one_mul]
  ring

end Gravity.ClockRecursion.Space
