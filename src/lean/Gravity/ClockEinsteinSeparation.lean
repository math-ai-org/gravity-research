module
public import Gravity.ClockEinsteinSymmetry

/-! The six metric probes separate the symmetric spatial residual.
Both slots are raised by the inverse of the measured metric. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockRecursion.Space
open ClockKinetic Filter Topology Set MeasureTheory
open scoped ContDiff Matrix Matrix.Norms.Operator
open Potential
open Jet (smooth Triple Quad)
open Gravity.ClockRecursion.Potential.Normal (Γ ricci compatible gammaSym)

namespace Observer
variable (z : Observer) (s : compatible z.site) (p : z.q.PosDef)

open Gravity.ClockRecursion.Potential.Normal (outer Hess)
variable {N : Patch → ℝ} {x : Patch}

variable {z} {B U : ℝ} {P D : X}
variable (b : 0 < B) (u : NormalPath z B P D) (n : Lapse z N x)

include s p n
theorem symmetricSpace (e : exactTrace z.site) (r : smooth N) :
    (Matrix.of z.spaceRicci)ᵀ = Matrix.of z.spaceRicci := by
  have m : (Matrix.of (ricci z.site))ᵀ = Matrix.of (ricci z.site) := by
    ext i j
    exact z.ricciSym s e j i
  have v : (Matrix.of z.accelerationD)ᵀ = Matrix.of z.accelerationD := by
    ext i j
    change z.accelerationD j i = z.accelerationD i j
    apply mul_left_cancel₀ n.pos.ne'
    rw [← n.hessEq,← n.hessEq,hess,hess,Jet.commute r j i]
    simp only [gammaSym s _ j i]
  rw [z.spatialProjection s p]
  simp only [Matrix.transpose_sub,Matrix.transpose_add,Matrix.transpose_smul,m,v,
    z.normalSym,z.transposeK,z.transposeKW]

theorem symmetricResidual (e : exactTrace z.site) (r : smooth N) (B U : ℝ) :
    (z.residual B U)ᵀ = z.residual B U := by
  have v : (Matrix.of (outer z.site.2.1.2))ᵀ = Matrix.of (outer z.site.2.1.2) := by
    ext i j
    exact mul_comm _ _
  simp only [residual,Matrix.transpose_sub,Matrix.transpose_add,Matrix.transpose_smul,
    symmetricSpace s p n e r,show z.qᵀ = z.q from metricSym _,v]

theorem detects (e : exactTrace z.site) (r : smooth N)
    (a : ∀ w, z.test B U w = 0) : z.residual B U = 0 := by
  let M := z.A * z.residual B U * z.A
  have h : Mᵀ = M := by
    simp only [M,Matrix.transpose_mul,z.transposeA,symmetricResidual s p n e r,Matrix.mul_assoc]
  have g : sym (fun i j => M i j) := fun i j =>
    congrArg (fun Y : Mat => Y j i) h
  have c (w : X) : ∑ i, ∑ j, M i j * Potential.tensor w i j = 0 := by
    have d := a w
    unfold test shape at d
    rw [← Matrix.mul_assoc] at d
    change (M * curvature w).trace = 0 at d
    simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,curvature,Matrix.of_apply] at d
    simpa only [symmetric w] using! d
  have l : M = 0 := by
    ext i j
    have y := c (axis (slot i j))
    rw [extract g] at y
    exact (mul_eq_zero.mp y).resolve_left (by split <;> norm_num)
  have q := congrArg (fun Y : Mat => z.q * Y * z.q) l
  simp only [M,← Matrix.mul_assoc,z.right p,one_mul,mul_zero,zero_mul] at q
  rwa [Matrix.mul_assoc,z.left p,mul_one] at q

include b u
theorem spatialEquation (e : exactTrace z.site) (r : smooth N)
    (a : ∀ w, N x * pairing z.shift P D w + reaction B U z.site P N x w = 0) :
    z.wave = 0 ∧ ∀ i j : I, z.equations B U (some i) (some j) := by
  obtain ⟨v,m⟩ := separate s p b u n a
  have h := detects s p n e r m
  refine ⟨v,fun i j => sub_eq_zero.mp ?_⟩
  rw [← z.entry,h]
  rfl

end Observer
end Gravity.ClockRecursion.Space
