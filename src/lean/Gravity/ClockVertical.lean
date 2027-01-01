module
public import Gravity.ClockGauge

/-! Check the vertical direction against the ADM metric with fixed
spatial block and independently varied lapse and shift. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockADM
open TorusConnection TorusShiftRate TorusDensitized TorusCotangent TorusNormalTrace
open TorusJetCoefficients (pairing flux)
open TorusADM (Split space Shift Spatial normal)
open TorusCoordinates (Mat)
open TorusPivot (Symmetric)
open HarmonicJets (Index Vec)
open scoped Matrix.Norms.Operator Matrix ContDiff Topology
variable {G : Mat} {N : ℝ} {β : Shift} {A C : Tensor}
open TorusJetDensity TorusTranslationForm
open TorusFrame (Components)
open TorusCoefficients (order)
open TorusSpacetime (Field)
open TorusParseval (Torus)
open TorusHamiltonian (metric mom)
open TorusModes (Phase)
open TorusADMOpen (lapse)
open Filter

def assemble (Q : Spatial) (N : ℝ) (β : Shift) :=
  TorusCauchy.block (-(N^2) + β ⬝ᵥ Q *ᵥ β) (Q *ᵥ β) Q

def spatial (f : Vec) : Shift := fun i => f i.succ

theorem same (a : Split G N β) (s : Symmetric G) :
    assemble (space G) N β = G := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [assemble,TorusCauchy.block,← a.time,← a.shift]
  · exact s _ _
  · rfl

theorem component (s : Symmetric G) (f : Vec) (i j : Index) :
    vertical G (along N β f) i j = (if j = 0 then (G *ᵥ along N β f) i else 0) +
      (if i = 0 then (G *ᵥ along N β f) j else 0) := by
  simp only [vertical,Matrix.add_apply,Matrix.mul_apply,column,Matrix.of_apply,Matrix.transpose_apply,
    mul_ite,ite_mul,mul_zero,zero_mul,Finset.sum_ite_irrel,Finset.sum_const_zero]
  congr 1
  split <;> [skip;rfl]
  rw [Matrix.mulVec,dotProduct]
  exact Finset.sum_congr rfl fun _ _ => by rw [s,mul_comm]

theorem normalAction (a : Split G N β) (s : Symmetric G) (f : Vec) :
    (G *ᵥ along N β f) 0 = -N*f 0 + spatial f ⬝ᵥ space G *ᵥ β ∧
    ∀ j : Fin 3, (G *ᵥ along N β f) j.succ = (space G *ᵥ spatial f) j := by
  rw [along,Matrix.mulVec_add,Matrix.mulVec_smul,TorusADM.normalValue a s]
  constructor
  · simp only [Pi.add_apply,Pi.smul_apply,Pi.single_eq_same,smul_eq_mul]
    have u : (Fin.cons (0:ℝ) (fun i => f i.succ) : Vec) 0 = 0 := rfl
    rw [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,u,mul_zero,zero_add]
    congr 1
    · have l := a.lapse
      field_simp
    exact Finset.sum_congr rfl fun i _ => by rw [s,a.shift,mul_comm];rfl
  intro j
  simp only [Pi.add_apply,Pi.smul_apply,Pi.single_eq_of_ne (Fin.succ_ne_zero j),smul_zero,zero_add]
  rw [Matrix.mulVec,dotProduct,Fin.sum_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ,mul_zero,zero_add]
  rfl

theorem direction (a : Split G N β) (s : Symmetric G) (f : Vec) (i j : Index) :
    HasDerivAt (fun r : ℝ =>
      assemble (space G) (N+r*f 0) (β+r • spatial f) i j) (vertical G (row G f) i j) 0 := by
  let b := fun r : ℝ => β+r • spatial f
  have d (i : Fin 3) : HasDerivAt (fun r => b r i) (spatial f i) 0 := by
    simpa only [one_mul] using! ((hasDerivAt_id' (0:ℝ)).mul_const (spatial f i)).const_add (β i)
  have e (i : Fin 3) : HasDerivAt (fun r => (space G *ᵥ b r) i) ((space G *ᵥ spatial f) i) 0 :=
    HasDerivAt.fun_sum (u := Finset.univ) fun j _ => (d j).const_mul (space G i j)
  have v := normalAction a s f
  rw [row,readLapse a,readShift a,component s]
  cases i using Fin.cases <;> cases j using Fin.cases
  · have l : HasDerivAt (fun r : ℝ => N+r*f 0) (f 0) 0 := by
      simpa only [one_mul] using! ((hasDerivAt_id' (0:ℝ)).mul_const (f 0)).const_add N
    have h := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (d i).fun_mul (e i)
    have sym : β ⬝ᵥ space G *ᵥ spatial f = spatial f ⬝ᵥ space G *ᵥ β := by
      rw [Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose,
        a.positive.isHermitian.isSymm.eq,dotProduct_comm]
    have z := ((l.pow 2).neg).add h
    simp only [b,zero_smul,add_zero,Finset.sum_add_distrib,zero_mul] at z
    convert! z using 1
    simp only [ite_true,v.1,show ∑ i, β i * (space G *ᵥ spatial f) i = _ from sym,dotProduct]
    ring
  · rename_i j; simpa only [Fin.succ_ne_zero,ite_false,ite_true,zero_add,v.2] using! e j
  · rename_i i; simpa only [Fin.succ_ne_zero,ite_false,ite_true,add_zero,v.2] using! e i
  · simp only [Fin.succ_ne_zero,ite_false,zero_add]
    exact hasDerivAt_const _ _

end Gravity.ClockADM
