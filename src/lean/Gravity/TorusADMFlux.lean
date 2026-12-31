module
public import Gravity.TorusNormalTrace

/-! Identify the translated spatial momentum with the ADM
covector. Here k is the second fundamental form in coordinates
for the normal covector (-N,0,0,0). -/
noncomputable section
@[expose] public section
namespace Gravity.TorusADMFlux
open TorusConnection TorusShiftRate TorusDensitized TorusCotangent TorusNormalTrace
open TorusJetCoefficients (pairing flux)
open TorusADM (Split space Shift Spatial)
open TorusCoordinates (Mat)
open TorusPivot (Symmetric)
open HarmonicJets (Index)
open scoped Matrix.Norms.Operator
open scoped Matrix

variable {G : Mat} {N : ℝ} {β : Shift} {A C : Tensor}

def second (N : ℝ) (C : Tensor) : Spatial :=
  Matrix.of fun i j => N * C i.succ 0 j.succ

def momentum (B : ℝ) (q k : Spatial) :=
  (B * Real.sqrt q.det) • (q⁻¹ * k * q⁻¹ - (q⁻¹ * k).trace • q⁻¹)

theorem restrict (Q Y : Spatial) :
    includeQ Q * Y * (includeQ Q)ᵀ = extend (Q * Y * Qᵀ) := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [Matrix.mul_apply,includeQ,extend,TorusCauchy.block,Function.swap]

theorem part (a : Split G N β) (s : Symmetric G) (B : ℝ) (Y : Spatial)
    (y : Y.IsSymm) (C : Tensor) :
    pairing (flux B C 0 0) (H G * lift β Y * G⁻¹) =
      -B * vol G * spatialTrace ((space G)⁻¹ * Y * (space G)⁻¹) C := by
  let Q := (space G)⁻¹
  have q : Qᵀ = Q := a.positive.isHermitian.isSymm.inv.eq
  let M := Q * Y * Q
  have m : Mᵀ = M := by simp [M,Matrix.transpose_mul,q,y.eq,Matrix.mul_assoc]
  have b := restriction M C
  simp only [m] at b
  have e (i : Index) : extend M i 0 = 0 := by cases i using Fin.cases <;> rfl
  have inv : H G * lift β Y * G⁻¹ = vol G • extend M := by
    rw [H,Matrix.smul_mul,Matrix.smul_mul,product a s,restrict,q]
  have u : (∑ i, ∑ j, extend M i j * C i 0 j) = spatialTrace M C := by
    have l (i j : Index) : extend M i j = extend M j i := by
      cases i using Fin.cases <;> cases j using Fin.cases
      · rfl
      · rfl
      · rfl
      exact (show M.IsSymm from m).apply _ _
    refine Eq.trans ?_ b
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [l]
  rw [inv,map_smul,smul_eq_mul,paired,u]
  simp only [e,zero_mul,Finset.sum_const_zero,zero_sub]
  dsimp [M,Q]
  ring

theorem spatial (t : TorsionFree C) (Q : Spatial) (N : ℝ) :
    (Q * second N C).trace = N * spatialTrace Q C := by
  simp only [second,spatialTrace,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,
    Matrix.of_apply,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [t]; ring

theorem action (t : TorsionFree C) (q Y : Spatial) (N B : ℝ) :
    (momentum B q (second N C) * Y).trace =
    B * (N * Real.sqrt q.det) *
      (spatialTrace (q⁻¹ * Y * q⁻¹) C -
       (q⁻¹ * Y).trace * spatialTrace q⁻¹ C) := by
  have e :
      (q⁻¹ * second N C * q⁻¹ * Y).trace = ((q⁻¹ * Y * q⁻¹) * second N C).trace := by
    rw [Matrix.mul_assoc (q⁻¹ * second N C),Matrix.mul_assoc (q⁻¹ * Y),
      Matrix.trace_mul_comm]
  rw [momentum,Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul,sub_mul,Matrix.trace_sub,
    e,Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul,spatial t,spatial t]
  ring

theorem identify (a : Split G N β) (s : Symmetric G) (u : Sym A)
    (h : contracted G⁻¹ (gamma G A) = 0) (B : ℝ) {Y : Spatial} (y : Y.IsSymm) :
    pairing (flux B (gamma G A) 0 0) (fderiv ℝ H G (lift β Y)) -
      B * (fderiv ℝ H G (lift β Y)) 0 0 * TorusCotangent.div G (fun i => A i.succ) =
    (momentum B (space G) (second N (gamma G A)) * Y).trace := by
  have z : (H G * lift β Y * G⁻¹) 0 0 = 0 := by
    rw [H,Matrix.smul_mul,Matrix.smul_mul,product a s,Matrix.smul_apply,Matrix.mul_apply]
    simp [includeQ]
  rw [TorusDensitized.variation (negative a s),TorusCotangent.trace a s,map_sub,map_smul,
    smul_eq_mul,fullPair a s B h,part a s B Y y,Matrix.sub_apply,z,sub_zero,
    Matrix.smul_apply,smul_eq_mul,ratio a s,volEq a s,total a s u h,action (torsion G u)]
  have p := a.lapse
  field_simp
  ring

end Gravity.TorusADMFlux
