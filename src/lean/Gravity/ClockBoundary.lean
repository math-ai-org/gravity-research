module
public import Gravity.ClockVerticalFlux

/-! Test a shift by its three spatial components and a lapse by its
absolute variation. Integrating the spatial shift derivative by parts
gives the second term of the boundary covector. -/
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

def along (N : ℝ) (β : Shift) (f : Vec) : Vec :=
  (f 0 / N) • normal β + Fin.cons 0 (fun i => f i.succ)

def offset (B : ℝ) (G : Mat) (N : ℝ) (d : Fin 3 → Mat) (f : Vec) :=
  -B * (H G 0 0 * (f 0 / N) * TorusCotangent.div G d +
    ∑ i : Fin 3, f i.succ * fderiv ℝ H G (d i) 0 0)

theorem verticalPair (a : Split G N β) (s : Symmetric G) (h : TorsionFree C)
    (B : ℝ) (v : Vec) : pairing (flux B C 0 0) (fderiv ℝ H G (vertical G v)) =
      -B * H G 0 0 * (v ⬝ᵥ weight C β - v 0 * N^2 * contracted G⁻¹ C 0) := by
  rw [paired,contraction a s h]
  simp only [timeColumn a s,weight,dotProduct,mul_sub,Finset.sum_sub_distrib,
    mul_left_comm _ (2:ℝ),mul_assoc,← Finset.mul_sum]
  ring

theorem transverse (v : Vec) (f : Vec) :
    along N β f ⬝ᵥ v = (f 0 / N) * (normal β ⬝ᵥ v) + ∑ i : Fin 3, f i.succ * v i.succ := by
  rw [along,add_dotProduct,smul_dotProduct,smul_eq_mul]
  congr 1
  rw [dotProduct,Fin.sum_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ,zero_mul,zero_add]

theorem action (a : Split G N β) (s : Symmetric G) (u : Sym A)
    (B : ℝ) (f : Vec) :
    pairing (flux B (gamma G A) 0 0) (fderiv ℝ H G (vertical G (along N β f))) =
      offset B G N (fun i => A i.succ) f := by
  have z : along N β f 0 = f 0 / N := by simp [along,normal]
  rw [verticalPair a s (torsion G u),transverse,z,offset,← normalWeight a s u]
  have e : (∑ i : Fin 3, f i.succ * fderiv ℝ H G (A i.succ) 0 0) =
      H G 0 0 * (∑ i : Fin 3, f i.succ * weight (gamma G A) β i.succ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← show change G A i.succ = fderiv ℝ H G (A i.succ) from rfl,spatialWeight a s u]
    ring
  rw [e]
  ring

theorem extra (B : ℝ) (C : Tensor) (c : Vec) (M : Mat) :
    pairing (flux B C c 0) M =
      pairing (flux B C 0 0) M + ∑ i, M i 0 * B * c i := by
  have e (i j : Index) : M i j * flux B C c 0 i j =
      M i j * flux B C 0 0 i j + if j = 0 then M i 0 * B * c i else 0 := by
    by_cases h : j = 0
    · subst j; simp [flux]; ring
    simp [flux,h,Ne.symm h]
  change TorusPalatini.pair M _ = TorusPalatini.pair M _ + _
  simp only [TorusPalatini.pair,e,Finset.sum_add_distrib,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true]

theorem penalty (a : Split G N β) (s : Symmetric G) (C : Tensor) (B : ℝ) (v c : Vec) :
    pairing (flux B C c 0) (fderiv ℝ H G (vertical G v)) =
      pairing (flux B C 0 0) (fderiv ℝ H G (vertical G v)) - B * H G 0 0 * (v ⬝ᵥ c) := by
  rw [extra,sub_eq_add_neg]
  congr 1
  rw [dotProduct,Finset.mul_sum,← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ => by rw [timeColumn a s];ring

end Gravity.ClockADM
