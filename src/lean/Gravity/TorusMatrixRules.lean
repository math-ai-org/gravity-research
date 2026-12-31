module
public import Gravity.TorusFieldLimit

/-! Differentiation of the connection matrices and their products. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusMatrixRules
open TorusPartial
open TorusCoordinates (Mat)
open HarmonicJets (Index)
open scoped Matrix.Norms.Operator
open scoped Matrix ContDiff

variable {A B : Event → Mat} {p : Event}

def transpose : Mat →L[ℝ] Mat :=
  LinearMap.toContinuousLinearMap (𝕜 := ℝ)
    { toFun := Matrix.transpose
      map_add' := Matrix.transpose_add
      map_smul' := fun _ _ => Matrix.transpose_smul _ _ }

theorem add (a : smooth A p) (b : smooth B p) : smooth (fun q => A q + B q) p :=
  ContDiffAt.add a b

theorem sub (a : smooth A p) (b : smooth B p) : smooth (fun q => A q - B q) p :=
  ContDiffAt.sub a b

theorem mul (a : smooth A p) (b : smooth B p) : smooth (fun q => A q * B q) p :=
  ContDiffAt.mul a b

theorem trans (a : smooth A p) : smooth (fun q => (A q)ᵀ) p := a.clm transpose

theorem diffAdd (a : smooth A p) (b : smooth B p) (i : Index) :
    diff i (fun q => A q + B q) p = diff i A p + diff i B p :=
  (diffAlong (add a b) i).trans ((along a i).fun_add (along b i)).deriv

theorem diffSub (a : smooth A p) (b : smooth B p) (i : Index) :
    diff i (fun q => A q - B q) p = diff i A p - diff i B p :=
  (diffAlong (sub a b) i).trans ((along a i).fun_sub (along b i)).deriv

theorem diffMul (a : smooth A p) (b : smooth B p) (i : Index) :
    diff i (fun q => A q * B q) p = diff i A p * B p + A p * diff i B p := by
  have v := ((along a i).fun_mul (along b i)).deriv
  rw [initial] at v
  exact (diffAlong (mul a b) i).trans v

theorem diffTrans (a : smooth A p) (i : Index) :
    diff i (fun q => (A q)ᵀ) p = (diff i A p)ᵀ := TorusPartial.apply a transpose i

theorem entry (a : smooth A p) (i j k : Index) :
    diff i (fun q => A q j k) p = diff i A p j k :=
  TorusPartial.apply a (TorusDensitized.entry j k) i

theorem trace (a : smooth A p) (i : Index) :
    diff i (fun q => (A q).trace) p = (diff i A p).trace := by
  have b (j : Index) := a.clm (TorusDensitized.entry j j)
  exact (TorusRules.diffSum b i).trans (Finset.sum_congr rfl (fun j _ => entry a i j j))

theorem zero (p : Event) (i : Index) : diff i (fun _ => (0 : Mat)) p = 0 := by
  rw [diffAlong (show smooth (fun _ => (0 : Mat)) p from contDiffAt_const)]
  exact deriv_const _ _

end Gravity.TorusMatrixRules
