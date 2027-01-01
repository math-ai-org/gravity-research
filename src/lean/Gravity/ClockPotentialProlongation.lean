module
public import Gravity.ClockPotentialSymbol
public import Gravity.ClockPotentialSpatial

/-! Spatial prolongation of (δq/2, δφ) and its evaluation on a test
in a fixed configuration direction. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockRecursion
open ClockKinetic Filter Topology Set MeasureTheory
open scoped ContDiff
open Jet (smooth adjoint partialGrad partialHess evaluate Triple Second)

namespace Potential
open Jet (Spatial firstJet secondJet hessianJet gradientJet)

def field (a : Fin 7) : (Patch → X) →ₗ[ℝ] (Patch → ℝ) where
  toFun v x := v x a
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def derivatives (v : Patch → X) (x : Patch) : Site :=
  (v x,((fun i a b => D i (field (slot a b) v) x,fun i => D i (field 6 v) x),
    (fun i j a b => D i (D j (field (slot a b) v)) x,fun i j => D i (D j (field 6 v)) x)))

def prolong : Prolongation Site where
  op := {
    toFun := derivatives
    map_add' := by
      intro v w
      ext <;> simp [derivatives]
    map_smul' := by
      intro t v
      ext <;> simp [derivatives]
  }
  regular := by
    intro v h
    have s (i : Fin 7) : smooth (field i v) := contDiff_pi.mp h i
    change ContDiff ℝ ∞ (derivatives v)
    refine h.prodMk (ContDiff.prodMk (ContDiff.prodMk ?_ ?_) (ContDiff.prodMk ?_ ?_))
    · exact contDiff_pi.mpr fun i => contDiff_pi.mpr fun a => contDiff_pi.mpr fun b =>
        regularD i (s (slot a b))
    · exact contDiff_pi.mpr fun i => regularD i (s 6)
    · exact contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => contDiff_pi.mpr fun a =>
        contDiff_pi.mpr fun b => regularD i (regularD j (s (slot a b)))
    exact contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => regularD i (regularD j (s 6))

theorem axisVariation (a : Fin 7) {η : Patch → ℝ} (h : smooth η) (x : Patch) :
    prolong.op (alongAxis a η) x = Coefficients.change (axis a) η x := by
  have s (i k) : D i (field k (alongAxis a η)) = axis a k • D i η :=
    basisD _ _ _ _
  change derivatives (alongAxis a η) x = _
  ext <;> simp [derivatives,Coefficients.change,s,D_eq _ h,fun i j => D_eq i (Jet.pd h j),
    Jet.firstJet,Jet.secondJet,partialGrad,partialHess,tensor,alongAxis,mul_comm]

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]

def prolongs (π : B →L[ℝ] Site) (J : Prolongation B) :=
  ∀ v, ContDiff ℝ ∞ v → ∀ x, π (J.op v x) = derivatives v x

theorem prolongsSelf : prolongs (ContinuousLinearMap.id ℝ Site) prolong :=
  fun _ _ _ => rfl

end Potential
end Gravity.ClockRecursion
