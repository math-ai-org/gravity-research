module
public import Gravity.ClockLegendreNeighborhood
public import Gravity.ClockDegreeExtraction

/-! The configuration reading is the derivative of the difference of
the two generators in arbitrary compact momentum directions. The
bracket itself is computed from the Hamiltonian and prolongation of
the velocities. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockRecursion
open ClockKinetic Filter Topology Set MeasureTheory
open scoped ContDiff
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- Spatial derivatives of a configuration variation are linear in
the variation. The generator can use any finite collection of them. -/
structure Prolongation (B : Type) [NormedAddCommGroup B] [NormedSpace ℝ B] where
  op : (Patch → X) →ₗ[ℝ] (Patch → B)
  regular : ∀ v, ContDiff ℝ ∞ v → ContDiff ℝ ∞ (op v)

namespace Prolongation
variable (J : Prolongation B)
  (H : B → X → ℝ) (b : Patch → B) (N M : Patch → ℝ) (R : Patch → X)

def exchange (v : Patch → X) : Patch → B :=
  M • J.op (N • v) - N • J.op (M • v)

theorem exchangeScale (v : Patch → X) (t : ℝ) :
    J.exchange N M (t • v) = t • J.exchange N M v := by
  have a (K : Patch → ℝ) (w : Patch → X) : K • t • w = t • K • w := by
    funext y
    exact smul_comm (K y) t (w y)
  simp only [exchange,a,map_smul,smul_sub]
  funext y
  simp only [Pi.sub_apply,Pi.smul_apply,Pi.smul_apply']
  rw [smul_comm (M y) t,smul_comm (N y) t]

def velocities (P : Patch → X) (x : Patch) := momentum (H (b x)) (P x)

def defectDensity (P : Patch → X) (x : Patch) :=
  fderiv ℝ (Function.uncurry H) (b x,P x) (-(J.exchange N M (velocities H b P) x),0) -
    ∑ i, P x i * R x i

def defect (P : Patch → X) := ∫ x, J.defectDensity H b N M R P x

/-- Exactly the configuration part of the double bracket, tested
against the change of the canonical momenta. -/
def configuration (W : Set (B × X)) :=
  ∀ P Q : Patch → X, ContDiff ℝ ∞ P → HasCompactSupport P →
    ContDiff ℝ ∞ Q → HasCompactSupport Q → (∀ x, (b x,P x) ∈ W) →
    HasDerivAt (fun t : ℝ => J.defect H b N M R (P + t • Q)) 0 0

theorem restDefect (reg : ∀ x, Regular H (b x)) : J.defect H b N M R 0 = 0 := by
  have e : velocities H b 0 = 0 :=
    funext fun x => gradientZero (reg x).analytic (reg x).even
  simp [defect,defectDensity,e,exchange,show ((0,0) : B × X) = 0 from rfl]

theorem close {W : Set (B × X)} (reg : ∀ x, Regular H (b x))
    (law : J.configuration H b N M R W)
    {P : Patch → X} (d : ContDiff ℝ ∞ P) (c : HasCompactSupport P)
    (inside : ∀ t ∈ Ioo (-1:ℝ) 2, ∀ x, (b x,t • P x) ∈ W) :
    J.defect H b N M R P = 0 := by
  let f := fun t : ℝ => J.defect H b N M R (t • P)
  have h (t : ℝ) (ht : t ∈ Ioo (-1:ℝ) 2) : HasDerivAt f 0 t := by
    have g := law (t • P) P (contDiff_const.smul d) c.smul_left d c (inside t ht)
    have m := g.comp_of_eq t ((hasDerivAt_id' t).sub_const t) (by simp)
    simpa [Function.comp_def,← add_smul,f] using m
  have e := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (f := f) (fun t ht => (h t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (h t ht).deriv) (x := 1) (y := 0) (by norm_num) (by norm_num)
  simpa [f,J.restDefect H b N M R reg] using e

end Prolongation
end Gravity.ClockRecursion
