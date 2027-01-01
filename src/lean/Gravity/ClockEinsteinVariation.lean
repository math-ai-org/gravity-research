module
public import Gravity.ClockEinsteinModel

/-! The variation uses the original generator and the full spatial
prolongation. Its equality with the ADM variation follows on an open
neighborhood of the occupied jet before differentiation. -/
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

def tangent (H : E → X → ℝ) (z : E) (P : X) (D : E) :=
  fderiv ℝ (Function.uncurry H) (z,P) (D,0)

def move (J : Prolongation E) (η : Patch → ℝ) (w : X) :=
  J.op (fun y => η y • w)

def equation (J : Prolongation E) (H : E → X → ℝ) (q : Patch → E)
    (p : Patch → X) (N : Patch → ℝ) (O : Set Patch) (R : Patch → X → ℝ) :=
  ∀ w η, test O η →
    (∫ y, η y * R y w + O.indicator (fun x => N x * tangent H (q x) (p x) (move J η w x)) y) = 0

def fields (π : E →L[ℝ] Site) (q : Patch → E) :=
  derivatives (fun y => (π (q y)).1)

namespace Model
variable (m : Model π F H Ω W) (a : (z,P) ∈ W)
include m a

theorem tangentLine (D : E) :
    HasDerivAt (fun t : ℝ => canonical m.B m.U (π z + t • π D) P)
      (tangent H z P D) 0 := by
  have k := (m.regular.contDiffAt (m.domain.mem_nhds a)).differentiableAt (by simp)
  have r := Space.line (f := fun _ => (z,P)) (x := (0:Patch)) k (fun _ => (D,(0:X)))
  apply r.congr_of_eventuallyEq
  have c : Continuous (fun t : ℝ => (z + t • D,P)) := by fun_prop
  filter_upwards [(c.tendsto 0).eventually (m.domain.eventually_mem (by simpa using a))] with t ht
  simpa only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_zero,add_zero,
    Function.uncurry,map_add,map_smul] using! (m.identify ht).1.symm

omit a in
theorem value (c : (q x,p x) ∈ W) (g : fields π q x = π (q x)) (j : prolongs π J)
    (k : test O η) (w : X) (N : Patch → ℝ) :
    variation m.B m.U (fields π q) (probe η w) p N x =
      N x * tangent H (q x) (p x) (move J η w x) := by
  have v : π (move J η w x) = probe η w x := j _ (k.1.smul contDiff_const) x
  have l := (m.tangentLine c (move J η w x)).const_mul (N x)
  rw [v,← g] at l
  exact l.deriv

omit a in
theorem vary (c : ∀ y ∈ O, (q y,p y) ∈ W) (g : ∀ y ∈ O, fields π q y = π (q y))
    (j : prolongs π J) (k : test O η) (w : X) (N : Patch → ℝ) :
    variation m.B m.U (fields π q) (probe η w) p N =
      O.indicator (fun y => N y * tangent H (q y) (p y) (move J η w y)) := by
  funext y
  by_cases hy : y ∈ O
  · rw [Set.indicator_of_mem hy]
    exact m.value (c y hy) (g y hy) j k w N
  rw [Set.indicator_of_notMem hy]
  simp [variation,probeZero k w (mt (supported k) hy)]

end Model
end Gravity.ClockRecursion.Space
