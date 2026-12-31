module
public import Gravity.TorusSampleEdges
public import Gravity.TorusCalibration

noncomputable section
@[expose] public section
namespace Gravity.TorusSpinModes
open SpinRows SpinChart Filter Set
open scoped Topology ComplexInnerProductSpace ComplexConjugate ContDiff

open TorusModes SpinMatch SpinRecord TorusSamples SpinContinuum
open TorusCalibration (Q)
open TorusSampleEdges (diff)
variable {m : ℕ}

abbrev Group (m : ℕ) := Basis (Grid m)
def vertex (j : low m) := marked (steps m) (test X (sample j))
def edge (j : low m) := marked (steps m) (test Y (TorusSampleEdges.unit j))
def corr (j : low m) := Q m j / rows m

theorem same {j k : low m} (h : j.val.1 = k.val.1) : Q m j = Q m k := by
  simp only [Q,TorusIncidence.frequency,TorusIncidence.spectrum,TorusIncidence.angle,h]

theorem range (j : low m) (h : j.val.1 ≠ 0) : 0 < corr j ∧ corr j < 1 := by
  have t : 0 < (rows m:ℝ) := by exact_mod_cast TorusScheme.rowPos m
  have a := TorusIncidence.bounds j h
  exact ⟨div_pos (lt_of_lt_of_le (by norm_num) a.1) t,(div_lt_one t).mpr a.2⟩

theorem vv (j k : low m) : ⟪vertex j,vertex k⟫ = if j.val.1 = k.val.1 then 1 else 0 := by
  rw [vertex,vertex,gram,xx,TorusSamples.dot]
  split <;> simp

theorem ee (j k : low m) (h : j.val.1 ≠ 0) :
    ⟪edge j,edge k⟫ = if j.val.1 = k.val.1 then 1 else 0 := by
  rw [edge,edge,gram,yy,TorusSampleEdges.dot _ _ h]
  split <;> simp

theorem ve (j k : low m) (h : k.val.1 ≠ 0) :
    ⟪vertex j,edge k⟫ = if j.val.1 = k.val.1 then ↑(corr k) else 0 := by
  rw [vertex,edge,gram,xy]
  have e : (∑ l, TorusSampleEdges.unit k l * (sample j l.2 - sample j (steps m l.1 l.2))) =
      ((rows m : ℝ) / 48 / Q m k) * (diff (sample j) ⬝ᵥ diff (sample k)) := by
    rw [dotProduct,Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [TorusSampleEdges.unit,Q,diff,diff];ring
  rw [e,TorusSampleEdges.gradient,TorusSamples.dot]
  split
  · apply congrArg Complex.ofReal
    have p := TorusIncidence.bounds k h
    have q : 0 < Q m k := lt_of_lt_of_le (by norm_num) p.1
    have t : 0 < (rows m:ℝ) := by exact_mod_cast TorusScheme.rowPos m
    rw [corr]
    field_simp
    rw [Q,TorusIncidence.frequency]
    have s : 0 ≤ TorusIncidence.spectrum k := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [mul_pow,Real.sq_sqrt s]
    ring
  simp

theorem ev (j k : low m) (h : j.val.1 ≠ 0) :
    ⟪edge j,vertex k⟫ = if j.val.1 = k.val.1 then ↑(corr j) else 0 := by
  rw [← inner_conj_symm,ve k j h]
  by_cases a : j.val.1 = k.val.1 <;> simp [a,Ne.symm]

def width (j : low m) := Real.sqrt (1 - (corr j)^2)
def one (j : low m) := -vertex j
def two (j : low m) := (-Complex.I / width j) • (edge j - (corr j : ℂ) • vertex j)

theorem widthPos (j : low m) (h : j.val.1 ≠ 0) : 0 < width j :=
  Real.sqrt_pos.mpr (by obtain ⟨p,q⟩ := range j h; nlinarith)

theorem refOne (j : low m) : ⟪ref (steps m),one j⟫ = 0 := by
  rw [one,inner_neg_right,vertex,SpinRecord.orthogonal,neg_zero]

theorem refTwo (j : low m) : ⟪ref (steps m),two j⟫ = 0 := by
  simp only [two,inner_smul_right,inner_sub_right,vertex,edge,SpinRecord.orthogonal]
  ring

theorem first (j k : low m) : ⟪one j,one k⟫ = if j.val.1 = k.val.1 then 1 else 0 := by
  rw [one,one,inner_neg_left,inner_neg_right,neg_neg,vv]

theorem cross (j k : low m) (h : k.val.1 ≠ 0) : ⟪one j,two k⟫ = 0 := by
  rw [one,two,inner_neg_left,inner_smul_right,inner_sub_right,inner_smul_right,
    ve _ _ h,vv]
  split <;> ring

theorem second (j k : low m) (h : j.val.1 ≠ 0) (t : k.val.1 ≠ 0) :
    ⟪two j,two k⟫ = if j.val.1 = k.val.1 then 1 else 0 := by
  simp only [two,inner_smul_left,inner_smul_right,inner_sub_left,inner_sub_right,
    ee j k h,ev j k h,ve j k t,vv,Complex.conj_ofReal]
  split
  next a =>
    have w : corr j = corr k := by rw [corr,corr,same a]
    have eq : width j = width k := by rw [width,width,w]
    have p : (width k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (widthPos k t).ne'
    have b : (width k : ℂ)^2 = 1 - (corr k : ℂ)^2 := by
      have s : 0 < 1 - (corr k)^2 := Real.sqrt_pos.mp (widthPos k t)
      rw [width,← Complex.ofReal_pow,Real.sq_sqrt s.le]
      push_cast; rfl
    rw [w,eq,map_div₀,map_neg,Complex.conj_I,Complex.conj_ofReal]
    field_simp
    rw [b]
    linear_combination ((corr k : ℂ)^2 - 1) * Complex.I_sq
  ring

end Gravity.TorusSpinModes
