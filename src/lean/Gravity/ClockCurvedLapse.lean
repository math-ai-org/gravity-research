module
public import Gravity.ClockCurvedPoisson

/-! Realize the value, frame gradient and symmetric Hessian by a
compact smooth test in the normal frame. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockKinetic.Jet
open MeasureTheory Filter Topology Set
open scoped ContDiff

def covector (n : I → ℝ) : Patch →L[ℝ] ℝ :=
  ∑ i, n i • EuclideanSpace.proj i

def bilinear (H : Matrix3) : Patch →L[ℝ] Patch →L[ℝ] ℝ :=
  ∑ i, (EuclideanSpace.proj i).smulRight (covector (H i))

theorem covectorDir (n : I → ℝ) (i : I) : covector n (dir i) = n i := by
  simp [covector,dir,EuclideanSpace.single,PiLp.single_apply]

theorem bilinearDir (H : Matrix3) (i j : I) : bilinear H (dir i) (dir j) = H i j := by
  simp [bilinear,dir,EuclideanSpace.single,PiLp.single_apply,
    ite_smul]
  exact covectorDir _ j

def polynomial (t : ℝ) (n : I → ℝ) (H : Matrix3) (x : Patch) :=
  t + covector n x + bilinear H x x * (2:ℝ)⁻¹

def symm (H : Matrix3) (i j : I) := (H i j + H j i)/2

theorem partialPoly (t : ℝ) (n : I → ℝ) (H : Matrix3) (i : I) (x : Patch) :
    partialD i (polynomial t n H) x =
      n i + (bilinear H x (dir i) + bilinear H (dir i) x) / 2 := by
  have d := ((covector n).hasFDerivAt.const_add t).fun_add
    ((((bilinear H).hasFDerivAt.clm_apply (hasFDerivAt_id (𝕜 := ℝ) x))).mul_const (2:ℝ)⁻¹)
  simp only [id_eq] at d
  unfold partialD polynomial
  rw [d.fderiv]
  simp [covectorDir]
  ring

theorem hessPoly (t : ℝ) (n : I → ℝ) (H : Matrix3) (i j : I) :
    partialD j (partialD i (polynomial t n H)) 0 = symm H j i := by
  rw [show partialD i (polynomial t n H) = _ from funext (partialPoly t n H i)]
  have d := ((((bilinear H).flip (dir i)).hasFDerivAt (x := 0)).fun_add
    (bilinear H (dir i)).hasFDerivAt).mul_const (2:ℝ)⁻¹
  unfold partialD
  simp only [div_eq_mul_inv]
  change fderiv ℝ (fun x => n i + ((bilinear H).flip (dir i) x + bilinear H (dir i) x) * (2:ℝ)⁻¹)
    0 (dir j) = _
  rw [(d.const_add _).fderiv]
  simp [bilinearDir,symm]
  ring

def Realizes (N : Patch → ℝ) (t : ℝ) (n : I → ℝ) (H : Matrix3) :=
  smooth N ∧ HasCompactSupport N ∧ N 0 = t ∧ partialGrad N 0 = n ∧ partialHess N 0 = symm H

theorem realize (t : ℝ) (n : I → ℝ) (H : Matrix3) :
    ∃ N, Realizes N t n H := by
  obtain ⟨b,h,c,e,_⟩ := SpinSymbol.cutoff (K := {(0:Patch)}) isCompact_singleton
    isOpen_univ (subset_univ _)
  let P := polynomial t n H
  have s : smooth P := by unfold P polynomial smooth; fun_prop
  have eq : b * P =ᶠ[𝓝 (0:Patch)] P := by
    filter_upwards [e 0 (mem_singleton _)] with x hx
    simp [hx]
  have g (i : I) : partialD i (b*P) =ᶠ[𝓝 (0:Patch)] partialD i P := by
    filter_upwards [eq.fderiv (𝕜 := ℝ)] with y hy
    simp [partialD,hy]
  refine ⟨b*P,h.mul s,c.mul_right,eq.eq_of_nhds.trans (by simp [P,polynomial]),?_,?_⟩
  · funext i
    exact (g i).eq_of_nhds.trans (by simp [P,partialPoly])
  funext j i
  exact (congrArg (fun F : Patch →L[ℝ] ℝ => F (dir j)) (g i).fderiv_eq).trans
    (hessPoly t n H i j)

end Gravity.ClockKinetic.Jet
