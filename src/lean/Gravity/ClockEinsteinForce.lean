module
public import Gravity.ClockEinsteinVariation

/-! Pointwise response of the specified generator. The hypothesis
is its weak Hamilton equation, before any spatial integrations by parts. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockRecursion.Space
open ClockKinetic Filter Topology Set MeasureTheory
open scoped ContDiff Matrix Matrix.Norms.Operator
open Potential
open Jet (smooth Triple Quad)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {π : E →L[ℝ] Site} {J : Prolongation E} {F : Potential.Normal.Polynomial}
  {H : E → X → ℝ} {Ω : Set E} {W : Set (E × X)} {z : E} {P : X}

variable {q : Patch → E} {p : Patch → X} {N η : Patch → ℝ}
  {x : Patch} {O : Set Patch}

omit [FiniteDimensional ℝ E] in
theorem honest (π : E →L[ℝ] Site) (s : ContDiff ℝ ∞ q) : Honest (fields π q) :=
  genuine (π.contDiff.comp s).fst

namespace Model
variable (m : Model π F H Ω W) (o : IsOpen O) (n : smooth N)
  (s : ContDiff ℝ ∞ q) (u : ContDiff ℝ ∞ p) (j : prolongs π J)
  (c : ∀ y ∈ O, (q y,p y) ∈ W) (g : ∀ y ∈ O, fields π q y = π (q y))

include m o n s u j c g
theorem onPatch : Space.regular m.B m.U (fields π q) p N O := by
  intro η k w y hy
  have r := (m.regular.contDiffAt (m.domain.mem_nhds (c y hy))).continuousAt_fderiv (by simp)
  have z := r.comp (f := fun v => (q v,p v)) (s.continuous.continuousAt.prodMk_nhds
    u.continuous.continuousAt)
  have l : Continuous (move J η w) := (J.regular _ (k.1.smul contDiff_const)).continuous
  have b : ContinuousAt (fun v => N v * tangent H (q v) (p v) (move J η w v)) y :=
    n.continuous.continuousAt.mul (z.clm_apply
      (l.continuousAt.prodMk_nhds continuousAt_const))
  apply b.congr
  filter_upwards [o.mem_nhds hy] with i hi
  exact (m.value (c i hi) (g i hi) j k w N).symm

theorem point {R : Patch → X → ℝ}
    (rate : ∀ w, ∀ y ∈ O, ContinuousAt (fun z => R z w) y)
    (eq : equation J H q p N O R) (hx : x ∈ O) (w : X) :
    R x w + reaction m.B m.U (π (q x)) (p x) N x w = 0 := by
  have t : weak m.B m.U (fields π q) p N O R := by
    intro v η k
    rw [m.vary c g j k v N]
    exact eq v η k
  have pos (y) (hy : y ∈ O) : (metric (fields π q y).1).PosDef := by
    rw [g y hy]
    exact m.spatial (c y hy)
  rw [← g x hx]
  exact pointwise (honest π s) n w pos o (m.onPatch o n s u j c g) rate t hx

end Model
end Gravity.ClockRecursion.Space
