module
public import Gravity.ClockEulerTest

/-! The boundary integrals vanish on the given patch. The metric
need be positive only on the support of the probe. -/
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

include a b
theorem deltaSmooth {F : Site → ℝ} (u : ContDiffAt ℝ ∞ F (f x)) :
    ContDiffAt ℝ ∞ (delta F f d) x :=
  (((u.fderiv_right (m := ∞) (by simp)).comp x a.reg.contDiffAt).clm_apply b.reg.contDiffAt)

include h n
theorem compactRegular (j : I) :
    ContDiffAt ℝ ∞ (surface f d N j) x ∧ ContDiffAt ℝ ∞ (flow f d N j) x := by
  have m (i l : I) : ContDiffAt ℝ ∞ (fun y => mass (f y) i l) x :=
    (smoothMass h i l).comp x a.reg.contDiffAt
  have g (k i l : I) : ContDiffAt ℝ ∞ (dΓ f d k i l) x := deltaSmooth a b (smoothΓ h k i l)
  have u (i : I) : ContDiffAt ℝ ∞ (strain f d i j) x :=
    ((deltaSmooth a b (smoothMass h i j)).add
      ((deltaSmooth a b (smoothLog h)).mul (m i j))).neg
  refine ⟨(n.contDiffAt.mul ?_).sub (ContDiffAt.sum fun i _ =>
    (Jet.pd n i).contDiffAt.mul (u i)),?_⟩
  · exact (ContDiffAt.sum fun i _ => ContDiffAt.sum fun l _ => (m i l).mul (g j i l)).sub
      (ContDiffAt.sum fun i _ => ContDiffAt.sum fun l _ => (m i j).mul (g l i l))
  exact (n.contDiffAt.mul (contDiff_pi.mp b.reg.fst 6).contDiffAt).mul
    (ContDiffAt.sum fun i _ => (m i j).mul (contDiff_pi.mp a.reg.snd.fst.snd i).contDiffAt)

omit a b h n in
theorem compactDiv {W : I → Patch → ℝ}
    (c : HasCompactSupport η) (s : ∀ y ∈ tsupport η, ∀ i, ContDiffAt ℝ ∞ (W i) y)
    (z : ∀ y ∉ tsupport η, ∀ i, W i y = 0) :
    Integrable (div W) ∧ (∫ y, div W y) = 0 := by
  refine integratedDiv (fun i => contDiff_iff_contDiffAt.mpr ?_) (fun i =>
    HasCompactSupport.intro (show IsCompact (tsupport η) from c) fun y hy => z y hy i)
  intro y
  by_cases hy : y ∈ tsupport η
  · exact s y hy i
  apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
  filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds hy] with z' hz using z z' hz i

omit h b in
include k in
theorem discard (pos : ∀ y ∈ O, (metric (f y).1).PosDef) :
    (Integrable (div (surface f (probe η w) N)) ∧ (∫ y, div (surface f (probe η w) N) y) = 0) ∧
    (Integrable (div (flow f (probe η w) N)) ∧ (∫ y, div (flow f (probe η w) N) y) = 0) := by
  have r (y) (hy : y ∈ tsupport η) := compactRegular (x := y) a (probeGenuine k w)
    (pos y (supported k hy)) n
  have z (y) (hy : y ∉ tsupport η) := zeroBoundary (f := f) (N := N) (probeZero k w hy)
  exact ⟨compactDiv k.2.1 (fun y hy i => (r y hy i).1) (fun y hy i => (z y hy i).1),
    compactDiv k.2.1 (fun y hy i => (r y hy i).2) (fun y hy i => (z y hy i).2)⟩

end Gravity.ClockRecursion.Space
