module
public import Gravity.TorusCotangent

/-! A site covector on the open phase space. A spatial variation
acts by a cotangent lift minus the derivative of the boundary term.
No constraint or gauge condition is used in this definition. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusTranslationForm
open TorusCotangent TorusDensitized TorusCoordinates TorusFrame
open TorusADM (space Shift Spatial Split)
open TorusPivot (Symmetric)
open HarmonicJets (Index)
open scoped Matrix.Norms.Operator
open scoped Matrix ContDiff Topology

def encode : Mat →L[ℝ] Components :=
  LinearMap.toContinuousLinearMap (𝕜 := ℝ)
    { toFun := fun Y => pack (entries Y,0)
      map_add' := by
        intro Y Z
        rw [← map_add]
        simp; rfl
      map_smul' := by
        intro c Y
        rw [← map_smul]
        simp; rfl }

def translated (B : ℝ) (G : Mat) (d : Fin 3 → Mat) (b : Components) (Y : Spatial) :=
  let U := lift (shift G) Y
  b ⬝ᵥ encode U - B * (fderiv ℝ H G U) 0 0 * div G d

def pi (B : ℝ) (G : Mat) (d : Fin 3 → Mat) (b : Components) (i : Fin 6) :=
  translated B G d b (GraphSites.sym (Pi.single i 1))

variable {G : Mat} {N : ℝ} {β : Shift}

theorem adjustment (a : Split G N β) (s : Symmetric G)
    (B : ℝ) (d : Fin 3 → Mat) (b : Components) (Y : Spatial) :
    translated B G d b Y = b ⬝ᵥ encode (lift β Y) -
      fderiv ℝ (fun M => boundary B M (div G d)) G (lift β Y) := by
  rw [translated,readShift a]
  have h := (TorusDensitized.smooth (negative a s)).differentiableAt (by simp)
  have c := (((entry 0 0).hasFDerivAt.comp G h.hasFDerivAt).const_mul B).mul_const (div G d)
  have e : fderiv ℝ (fun M => boundary B M (div G d)) G (lift β Y) =
      div G d * (B * (fderiv ℝ H G (lift β Y)) 0 0) := DFunLike.congr_fun c.fderiv _
  rw [e,mul_comm (div G d)]

theorem expands (v : Fin 6 → ℝ) :
    GraphSites.sym v = ∑ i, v i • GraphSites.sym (Pi.single i 1) := by
  ext i j
  rw [Matrix.sum_apply,Fin.sum_univ_six]
  fin_cases i <;> fin_cases j <;> norm_num [GraphSites.sym,Pi.single_apply]

theorem dual (B : ℝ) (G : Mat) (d : Fin 3 → Mat) (b : Components) (v : Fin 6 → ℝ) :
    pi B G d b ⬝ᵥ v = translated B G d b (GraphSites.sym v) := by
  rw [expands]
  simp only [translated,lift,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,
    Matrix.smul_mul,map_sum,map_smul,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
    dotProduct_sum,dotProduct_smul,Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib]
  unfold dotProduct
  apply Finset.sum_congr rfl
  intro i _
  unfold pi translated lift dotProduct
  ring

theorem smoothSpace : ContDiff ℝ ∞ space := by
  apply contDiff_iff_contDiffAt.mpr
  intro X
  apply GraphCoordinates.matrix
  intro i j
  exact (entry i.succ j.succ).contDiff.contDiffAt

theorem smoothShift (u : IsUnit (space G)) : ContDiffAt ℝ ∞ shift G := by
  have a := (GraphRank.smoothInv u).comp G smoothSpace.contDiffAt
  apply contDiffAt_pi.mpr
  intro i
  simp only [shift,Matrix.mulVec,dotProduct]
  apply ContDiffAt.sum
  intro j _
  exact ((GraphLog.entry i j).contDiff.contDiffAt.comp G a).mul
    (entry j.succ 0).contDiff.contDiffAt

theorem smoothLift (Y : Spatial) (β : Shift) : ContDiffAt ℝ ∞ (fun v => lift v Y) β := by
  have a (i : Fin 3) (j : Index) : ContDiffAt ℝ ∞ (fun v => axes v i j) β := by
    cases j using Fin.cases <;> simp [axes] <;> fun_prop
  apply GraphCoordinates.matrix
  intro i j
  simp only [lift,Matrix.mul_apply,Matrix.transpose_apply]
  exact ContDiffAt.sum fun k _ => (ContDiffAt.sum fun l _ =>
    (a l i).mul contDiffAt_const).mul (a k j)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {g : E → Mat} {D : E → Fin 3 → Mat} {b : E → Components} {x : E}

theorem smooth (p : (g x).det < 0) (u : IsUnit (space (g x)))
    (cg : ContDiffAt ℝ ∞ g x) (cd : ContDiffAt ℝ ∞ D x) (cb : ContDiffAt ℝ ∞ b x)
    (B : ℝ) (i : Fin 6) :
    ContDiffAt ℝ ∞ (fun y => pi B (g y) (D y) (b y) i) x := by
  have k := smoothShift u
  have l := (smoothLift (GraphSites.sym (Pi.single i 1)) _).comp x (k.comp x cg)
  have d : ContDiffAt ℝ ∞ (fun y => div (g y) (D y)) x := by
    apply ContDiffAt.sum
    intro j _
    exact contDiffAt_pi.mp (((k.fderiv_right (m := ∞) (by simp)).comp x cg).clm_apply
      (contDiffAt_pi.mp cd j)) j
  have h := (((TorusDensitized.smooth p).fderiv_right (m := ∞) (by simp)).comp x cg).clm_apply l
  exact (ContDiffAt.sum fun j _ => (contDiffAt_pi.mp cb j).mul
    (contDiffAt_pi.mp (encode.contDiff.contDiffAt.comp x l) j)).sub
    ((contDiffAt_const.mul ((entry 0 0).contDiff.contDiffAt.comp x h)).mul d)

end Gravity.TorusTranslationForm
