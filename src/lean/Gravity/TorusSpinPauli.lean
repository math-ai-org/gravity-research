module
public import Gravity.TorusSpinBasis

noncomputable section
@[expose] public section
namespace Gravity.TorusSpinPauli
open SpinRows SpinChart Filter Set
open scoped Topology ComplexInnerProductSpace ComplexConjugate ContDiff


open SpinRecord SpinMatch SpinSigns TorusSamples TorusSpinModes TorusSpinRow TorusModes
open TorusSpinColumns (momentum scale position)
variable {m : ℕ}

def sigma₂ (q : Row (Group m)) : Row (Group m) :=
  WithLp.toLp 2 fun p => if p.2 then Complex.I * q (p.1,false)
    else -Complex.I * q (p.1,true)

def readEdge (j : low m) (r : Record (Grid m)) :=
  test (fun i r => sign (y r i)) (TorusSampleEdges.unit j) r

theorem signs (j : low m) (r : Record (Grid m)) :
    test Y (TorusSampleEdges.unit j) r = sign r.1 * readEdge j r := by
  simp only [readEdge,test,Y,Finset.mul_sum,mul_left_comm]

theorem pauli (g : ℝ) (j : low m) (r : Record (Grid m)) (b : Bool) :
    momentum g j (r,b) =
      ((scale g j * readEdge j r : ℝ) : ℂ) * sigma₂ (ref (steps m)) (r,b) := by
  cases b <;> cases h : r.1 <;>
    simp [momentum,edge,marked,signs,ref,sigma₂,amplitude,h,sign] <;> ring

theorem insert (j : Active m) (u : Row (Group m)) (r : TorusSpinBasis.Records m) :
    row j u r = u (r (sector j)) *
      ∏ i ∈ Finset.univ.erase (sector j), ref (steps m) (r i) := by
  simp only [TorusSpinRow.row,tensor,WithLp.ofLp_toLp]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (sector j))]
  simp only [ite_true]
  congr 1
  exact Finset.prod_congr rfl fun i hi => by rw [ite_eq_right (Finset.mem_erase.mp hi).1]

theorem linear (j : Active m) (a b : ℂ) (u v : Row (Group m)) :
    row j (a • u + b • v) = a • row j u + b • row j v := by
  refine PiLp.ext fun r => ?_
  simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,insert]
  ring

end Gravity.TorusSpinPauli
