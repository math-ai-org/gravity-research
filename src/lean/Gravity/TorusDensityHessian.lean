module
public import Gravity.TorusBlocks

/-! Build the Lagrangian Hessian from the density in the field
coordinates of the atlas. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusDensityHessian
open TorusModes TorusLocal TorusBlocks TorusMaterial TorusPointHessian
open TorusPhysical TorusFrame TorusParseval TorusCoordinates MeasureTheory
open TorusMultiplication (operator)
open scoped ContDiff

variable {s : ℕ} {C : TorusLegendre.Coefficients} {B : ℝ}
  {A : TorusDensity.Atlas s C B} {e : Components → Tetrad} {y : Phase}

def state (C : TorusLegendre.Coefficients) (y : Phase) : Args :=
  (y.fst,TorusLegendre.velocity C y)

def Hessian (B : ℝ) (e : Components → Tetrad) (x : Point) : Form :=
  fderiv ℝ (fderiv ℝ (integrand B e)) x

def Regular (hs : 3 ≤ s) (C : TorusLegendre.Coefficients) (B : ℝ)
    (e : Components → Tetrad) (y : Phase) :=
  ∀ z, ContDiffAt ℝ 2 (integrand B e) (sample hs (state C y) z)

theorem continuous {hs : 3 ≤ s} (h : Regular hs C B e y) :
    Continuous fun z => Hessian B e (sample hs (state C y) z) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  have d : ContDiffAt ℝ 1 (fderiv ℝ (integrand B e)) (sample hs (state C y) z) :=
    (h z).fderiv_right (by norm_num)
  exact (d.continuousAt_fderiv one_ne_zero).comp (sample hs (state C y)).continuous.continuousAt

def family (hs : 3 ≤ s) (C : TorusLegendre.Coefficients) (B : ℝ)
    (e : Components → Tetrad) (y : Phase) : Family :=
  ContinuousMap.mkD (fun z => Hessian B e (sample hs (state C y) z)) 0

theorem value {hs : 3 ≤ s} (h : Regular hs C B e y) (z : Torus) :
    family hs C B e y z = Hessian B e (sample hs (state C y) z) := by
  simp only [family,ContinuousMap.mkD_apply_of_continuous (continuous h)]

theorem principalBlock (c : Chart) (nz : B ≠ 0) (i j : Column) :
    TorusBlocks.principal (TorusCharacteristics.system c nz) i j =
    operator (matrix c B (column c (number i)) (column c (number j))) := by
  cases i <;> cases j <;> rfl

theorem fits {hs : 3 ≤ s} (Z : Frames A) (nz : B ≠ 0) (hy : y.fst ∈ A.region)
    (g : Generated hs A e) (h : Regular hs C B e y) :
    Fits (family hs C B e y) (blocks Z nz y) := by
  intro i j
  let c := select Z y
  rw [blocks,principalBlock]
  apply ContinuousLinearMap.ext
  intro u
  apply TorusSynthesis.unique
  filter_upwards [TorusMultiplication.action (block (family hs C B e y) (index i) (index j)) u,
    TorusMultiplication.action (matrix c B (column c (number i)) (column c (number j))) u,
    g (state C y) hy] with z a b hz
  rw [a,b]
  have ce : c.e z = e (sample hs (state C y) z (some none)) :=
    (congrFun (selected Z hy) z).trans hz
  let v := read 0 u z
  apply TorusMaterial.separate
  intro w
  change ∑ l, TorusBlocks.extract (index i) (index j) (family hs C B e y z) v l * w l =
    ∑ l, point B (c.e z) (cov (c.e z) i) (cov (c.e z) j) v l * w l
  rw [TorusBlocks.test,TorusMaterial.test,value h,ce]
  exact derivativeBlock (h z) i j v w

theorem represents {hs : 3 ≤ s} (Z : Frames A) (nz : B ≠ 0) (hy : y.fst ∈ A.region)
    (g : Generated hs A e) (h : Regular hs C B e y) :
    TorusLagrangian.Represents (blocks Z nz y) (potential (family hs C B e y)) s C y := by
  intro a v u w
  rw [TorusDifferentiation.actionHessian hs A nz g hy h,← assembled (fits Z nz hy g h),
    TorusBlocks.integral _ _ _ (jetRead hs (a,v)) (jetRead hs (u,w))]
  apply integral_congr_ae
  filter_upwards with z
  rw [value h]
  rfl

end Gravity.TorusDensityHessian
