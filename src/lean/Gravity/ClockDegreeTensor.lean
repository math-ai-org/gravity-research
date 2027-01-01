module
public import Gravity.ClockDegreeDivergence

/-! Independent first derivatives of the velocities force the tensor
part of the velocity derivative to vanish at every point of the chart. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockRecursion
open ClockKinetic Filter Topology Set MeasureTheory
open scoped ContDiff
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
open Jet (Triple)
variable {N M : Patch → ℝ}

namespace Geometry
variable (g : Geometry) {L : B × X → ℝ} {b : Patch → B} {O : Set Patch}
  (d : ContDiff ℝ ∞ b) (s : ∀ x v, ContDiffAt ℝ ∞ L (b x,v))

include d s in
theorem noTensorSlope (h : g.silent L b O) (op : IsOpen O) {x : Patch} (hx : x ∈ O) (v y : X) (i j : I) :
    fderiv ℝ (fun p : B × X => tensor L p.1 p.2 i j) (b x,v) (0,y) = 0 := by
  let D := fun k => fderiv ℝ (fun p : B × X => tensor L p.1 p.2 i k) (b x,v)
  let T : Patch →L[ℝ] X := (EuclideanSpace.proj j).smulRight y
  have a (k : I) : T (dir k) = if k = j then y else 0 := by
    simp [T,dir,EuclideanSpace.single,PiLp.single_apply,ite_smul,eq_comm]
  have e (k : I) :
      D k (fderiv ℝ b x (dir k),T (dir k)) =
        D k (fderiv ℝ b x (dir k),0) + if k = j then D k (0,y) else 0 := by
    rw [a]
    split
    · rw [← map_add]
      simp
    simp
  have reg := g.velocityJet d s h op hx v T i
  have origin := g.velocityJet d s h op hx v 0 i
  change (∑ k, D k (fderiv ℝ b x (dir k),T (dir k))) + _ = 0 at reg
  change (∑ k, D k (fderiv ℝ b x (dir k),0)) + _ = 0 at origin
  simp only [e,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true] at reg
  change D j (0,y) = 0
  linarith

theorem fiberDerivative {p : B} {w : X} (a : ContDiffAt ℝ ∞ L (p,w)) :
    fderiv ℝ (fun v : X => L (p,v)) w =
      (fderiv ℝ L (p,w)).comp (ContinuousLinearMap.inr ℝ B X) :=
  (((a.differentiableAt (by simp)).hasFDerivAt).comp (f := fun v : X => (p,v)) w
    ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id (𝕜 := ℝ) w))).fderiv

variable (parity : ∀ x v, L (b x,-v) = L (b x,v))

include d s parity in
theorem noTensor (h : g.silent L b O) (op : IsOpen O) {x : Patch} (hx : x ∈ O) (v : X) (i j : I) :
    tensor L (b x) v i j = 0 := by
  let A := fun p : B × X => tensor L p.1 p.2 i j
  let f := fun y : X => A (b x,y)
  have a (y) : ContDiffAt ℝ ∞ A (b x,y) := smoothTensor (s x y) i j
  have r : Differentiable ℝ f := fun y =>
    ((a y).comp y (f := fun w : X => (b x,w))
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
  have nil (y : X) : fderiv ℝ f y = 0 := by
    unfold f
    rw [fiberDerivative (a y)]
    ext w
    exact g.noTensorSlope d s h op hx y w i j
  have q : DifferentiableAt ℝ (fun w : X => L (b x,w)) 0 :=
    ((s x 0).comp 0 (f := fun w : X => (b x,w))
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
  have e := evenOrigin q (Eventually.of_forall (parity x))
  rw [fiberDerivative (s x 0)] at e
  have z : fderiv ℝ L (b x,0) (0,axis (slot i j)) = 0 :=
    congrArg (fun l : X →L[ℝ] ℝ => l (axis (slot i j))) e
  change f v = 0
  rw [is_const_of_fderiv_eq_zero r nil v 0]
  simp [f,A,tensor,z]

include d s parity in
theorem noMatter (h : g.silent L b O) (op : IsOpen O) {x : Patch} (hx : x ∈ O) (v : X) (i : I) (hi : g.u x i ≠ 0) :
    matter L (b x) v = 0 := by
  obtain ⟨w,a,c,e,_⟩ := prescribe x v 0
  have fl (k l : I) : flux L b w k l =ᶠ[𝓝 x] 0 := by
    filter_upwards [op.mem_nhds hx] with y hy
    exact g.noTensor d s parity h op hy (w y) k l
  have t := g.localIdentity d s h op a c hx i
  have z (j) : partialD j (flux L b w i j) x = 0 := by
    rw [partialD,(fl i j).fderiv_eq (𝕜 := ℝ)]
    simp
  simpa [z,lower,e,g.noTensor d s parity h op hx,hi] using t

end Geometry
end Gravity.ClockRecursion
