module
public import Gravity.ClockEulerMixed

/-! Vary the DeWitt term before substituting the Legendre relation. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockRecursion.Space
open ClockKinetic Filter Topology Set MeasureTheory
open scoped ContDiff Matrix Matrix.Norms.Operator
open Potential
open Jet (smooth Triple Quad)
open Gravity.ClockRecursion.Potential.Normal (Γ ricci compatible gammaSym)
variable {u w P v : X} {B U : ℝ}

def reversed (B : ℝ) (M : Mat) :=
  B⁻¹ • (M - (M.trace / 2) • (1 : Mat))

theorem contraction (B : ℝ) (M D : Mat) :
    2 * (reversed B M * D).trace =
      2 * (M * D).trace / B - 2 * M.trace * D.trace / (2*B) := by
  simp only [reversed,Matrix.smul_mul,sub_mul,one_mul,Matrix.trace_smul,Matrix.trace_sub,
    smul_eq_mul,div_eq_mul_inv,mul_inv_rev]
  ring

theorem evaluate (B : ℝ) (u P : X) :
    (reversed B (mixed u P) * mixed u P).trace = gravitational B u P := by
  simp only [gravitational,reversed,Matrix.smul_mul,sub_mul,one_mul,Matrix.trace_smul,
    Matrix.trace_sub,smul_eq_mul,div_eq_mul_inv,mul_inv_rev]
  ring

theorem gravitationalLine (e : (metric u).PosDef) (P w : X) (B : ℝ) :
    HasDerivAt (fun t : ℝ => gravitational B (u + t • w) P)
      (2 * (reversed B (mixed u P) * mixedRate u P w).trace) 0 := by
  have k := mixedLine e P w
  have s := ((squareTrace k).div_const B).fun_sub (((traceLineAt k).pow 2).div_const (2*B))
  simp only [zero_smul,add_zero,show 2-1 = 1 from rfl,pow_one,Nat.cast_ofNat] at s
  rw [contraction]
  exact s

def geoRate (B : ℝ) (u P w : X) :=
  4 * (reversed B (mixed u P) * mixed u P * shape u w).trace -
    (shape u w).trace * gravitational B u P

theorem geoLine (e : (metric u).PosDef) (P w : X) (B : ℝ) :
    HasDerivAt (fun t : ℝ => volumeAt (u+t • w) * gravitational B (u+t • w) P)
      (volumeAt u * geoRate B u P w) 0 := by
  have r := (volumeLine e w).fun_mul (gravitationalLine e P w B)
  simp only [zero_smul,add_zero,mixedRate,mul_sub,Matrix.mul_smul,Matrix.trace_smul,
    Matrix.trace_sub,smul_eq_mul,← Matrix.mul_assoc,evaluate] at r
  convert r using 1
  unfold geoRate
  ring

end Gravity.ClockRecursion.Space
