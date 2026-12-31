module
public import Gravity.GraphNetwork
public import Gravity.TorusGenerator
public import Gravity.TorusShift

/-! Periodic grids on the physical torus of side 48. The origin
may be placed at the observation point. -/
noncomputable section
@[expose] public section
namespace Gravity.GraphPeriodic
open GraphDirections GraphNetwork GraphStencil Filter
open TorusParseval (Torus)
open TorusShift (displacement)
open ScalarLocalization (Patch)
open scoped Topology

abbrev Cells (n : ℕ) := Fin 3 → ZMod (n+1)
abbrev Node (n : ℕ) := Fin (Fintype.card (Cells n))
def enumerate (n : ℕ) := Fintype.equivFin (Cells n)
def zero (n : ℕ) : Node n := enumerate n 0
def modulo (n : ℕ) (v : Z) : Cells n := fun i => v i
def spacing (n : ℕ) := 48 / ((n+1:ℕ) : ℝ)
def mesh (n : ℕ) : Grid (Node n) where
  step i v := enumerate n ((enumerate n).symm i + modulo n v)
  back i j v := by
    have e : modulo n (-v) = -modulo n v := by ext; simp [modulo]
    rw [← Equiv.eq_symm_apply,eq_comm (a := i),← Equiv.eq_symm_apply,eq_comm (b := (enumerate n).symm i),e,
      ← sub_eq_add_neg,eq_sub_iff_add_eq]
  a := spacing n
  pos := by unfold spacing; positivity

theorem refineGrid : Tendsto spacing atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp
    (tendsto_add_atTop_nat 1))

theorem separate (v w : Z) :
    ∀ᶠ n in atTop, modulo n v = modulo n w → v = w := by
  have a : ∀ᶠ n : ℕ in atTop, ∀ i, (w i - v i).natAbs < n :=
    eventually_all.mpr fun _ => eventually_gt_atTop _
  filter_upwards [a] with n hn
  intro h
  funext i
  have b := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp
    (show (v i : ZMod (n+1)) = w i from congrFun h i)
  exact (sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs b
    (by have := hn i; omega))).symm

theorem fine (F : Stencil) : ∀ᶠ n in atTop, Fine (mesh n) F := by
  have a : ∀ᶠ n in atTop, ∀ v ∈ F.D, (modulo n v = modulo n 0 → v = 0) ∧
      ∀ u ∈ F.D, (modulo n u = modulo n v → u = v) ∧
        (modulo n u = modulo n (-v) → u = -v) :=
    (eventually_all_finset _).mpr fun v _ => (separate v 0).and
      ((eventually_all_finset _).mpr fun u _ => (separate u v).and (separate u (-v)))
  filter_upwards [a] with n hn
  intro i v hv
  have b (u w : Z) (e : (mesh n).step i u = (mesh n).step i w) :
      modulo n u = modulo n w := add_left_cancel ((enumerate n).injective e)
  constructor
  · intro e
    apply (F.separate hv hv).1
    apply (hn v hv).1
    exact b v 0 (by rw [e]; simp [mesh,show modulo n 0 = 0 by ext; simp [modulo]])
  intro u hu
  obtain ⟨l,r⟩ := (hn v hv).2 u hu
  exact ⟨fun e => l (b _ _ e),fun e => (F.separate hu hv).2 (r (b _ _ e))⟩

def point (n : ℕ) (x : Torus) (i : Node n) : Torus :=
  x + fun k => ZMod.toAddCircle ((enumerate n).symm i k)

theorem origin (n : ℕ) (x : Torus) : point n x (zero n) = x := by
  ext k; simp [point,zero]

def tangent (v : Z) : Patch := ∑ i, real v i • TorusGenerator.axis i

theorem component (v : Z) (k : Fin 3) : tangent v k = real v k / 48 := by
  rw [tangent,Fin.sum_univ_three]
  fin_cases k <;> simp [TorusGenerator.axis] <;> ring

def near (x : Torus) (v : Z) (t : ℝ) := x + displacement (t • tangent v)

theorem neighbor (n : ℕ) (x : Torus) (v : Z) :
    point n x ((mesh n).step (zero n) v) = near x v (spacing n) := by
  funext k
  simp only [point,mesh,zero,Equiv.symm_apply_apply,zero_add,modulo,ZMod.toAddCircle_intCast,
    near,Pi.add_apply,displacement,PiLp.smul_apply,smul_eq_mul,component,spacing,real]
  congr 2
  ring

end Gravity.GraphPeriodic
