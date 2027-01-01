module
public import Gravity.ClockQuadratureTime

/-! Integrate the Gram matrix of the time paths and the squared
continuum error by a single positive quadrature. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockQuadratureTime
open Set Filter Topology MeasureTheory
open Matrix ClockBoson
open scoped ComplexConjugate ComplexInnerProductSpace Matrix
variable {α κ : Type} [Fintype α] [Fintype κ] {a b : ℝ}

structure Nodes (a b : ℝ) where
  m : ℕ
  t : Fin m → ℝ
  w : Fin m → ℝ
  inside : ∀ j, t j ∈ Icc a b
  nonneg : ∀ j, 0 ≤ w j
  total : ∑ j, w j = (measure a b).real Set.univ

def exactOn (d : Nodes a b) (f : ℝ → ℝ) :=
  (∫ x, f x ∂measure a b) = ∑ j, d.w j * f (d.t j)

theorem sample (hab : a ≤ b) (F : α → ℝ → ℝ)
    (reg : ∀ i, ContinuousOn (F i) (Icc a b)) :
    ∃ d : Nodes a b, ∀ i, exactOn d (F i) := by
  let g := fun t i => F i t
  have c : ContinuousOn g (Icc a b) := continuousOn_pi.mpr reg
  obtain ⟨m,t,w,mem,nn,sum,h⟩ := quadrature hab c
  refine ⟨⟨m,t,w,mem,nn,sum⟩,fun i => ?_⟩
  let l : (α → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  change (∫ x, l (g x) ∂measure a b) = ∑ j, w j * l (g (t j))
  rw [l.integral_comp_comm (integrable c),h,map_sum]
  exact Finset.sum_congr rfl fun _ _ => map_smul l _ _

variable {d : Nodes a b}

theorem exactSum {f : κ → ℝ → ℝ} (reg : ∀ k, ContinuousOn (f k) (Icc a b))
    (h : ∀ k, exactOn d (f k)) : exactOn d (fun t => ∑ k, f k t) := by
  unfold exactOn at *
  rw [integral_finsetSum _ (fun k _ => integrable (reg k))]
  simp only [h,Finset.mul_sum]
  rw [Finset.sum_comm]

theorem exactMul {f : ℝ → ℝ} (h : exactOn d f) (c : ℝ) :
    exactOn d (fun t => f t*c) := by
  rw [exactOn,integral_mul_const,h,Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _

def gram (g : κ → ℝ → α → ℝ) (i j : α) (t : ℝ) :=
  ∑ k, g k t i * g k t j

def project (z : α → ℂ) (v : α → ℝ) : ℂ := ∑ i, z i * (v i : ℂ)

def batch (g : κ → ℝ → α → ℝ) (z : α → ℂ) (t : ℝ) :=
  ∑ k, ‖project z (g k t)‖^2

theorem gramEq (g : κ → ℝ → α → ℝ) (z : α → ℂ) (t : ℝ) :
    batch g z t = ∑ i, ∑ j, gram g i j t * (conj (z i)*z j).re := by
  unfold batch project gram
  simp only [squareRow,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

def columns (d : Nodes a b) (g : κ → ℝ → α → ℝ) :
    Matrix α (Fin d.m × κ) ℂ :=
  Matrix.of fun i k => (Real.sqrt (d.w k.1) : ℂ) * (g k.2 (d.t k.1) i : ℂ)

omit [Fintype α] [Fintype κ] in
theorem realColumns (d : Nodes a b) (g : κ → ℝ → α → ℝ) :
    (columns d g)ᴴ = (columns d g)ᵀ := by
  ext
  simp [columns]

theorem exactBatch {g : κ → ℝ → α → ℝ} (c : ∀ k i, ContinuousOn (fun t => g k t i) (Icc a b))
    (h : ∀ i j, exactOn d (gram g i j)) (z : α → ℂ) : exactOn d (batch g z) := by
  rw [funext (gramEq g z)]
  have cg (i j : α) : ContinuousOn (gram g i j) (Icc a b) :=
    continuousOn_finsetSum _ (fun k _ => (c k i).mul (c k j))
  exact exactSum (fun i => continuousOn_finsetSum _ fun j _ =>
    (cg i j).mul continuousOn_const) (fun i =>
      exactSum (fun j => (cg i j).mul continuousOn_const)
        (fun j => exactMul (h i j) _))

theorem budgetEq {g : κ → ℝ → α → ℝ} (c : ∀ k i, ContinuousOn (fun t => g k t i) (Icc a b))
    (h : ∀ i j, exactOn d (gram g i j)) (z : α → ℂ) :
    (∫ t, batch g z t ∂measure a b) = ∑ k, ‖∑ i, z i * columns d g i k‖^2 := by
  rw [exactBatch c h z,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  rw [batch,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  have e : ∑ i, z i * columns d g i (j,k) =
      (Real.sqrt (d.w j):ℂ) * project z (g k (d.t j)) := by
    rw [project,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [e,norm_mul,mul_pow,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (d.nonneg j)]

theorem simultaneous (hab : a ≤ b) (g : κ → ℝ → α → ℝ)
    (c : ∀ k i, ContinuousOn (fun t => g k t i) (Icc a b))
    {f : ℝ → ℝ} (cf : ContinuousOn f (Icc a b)) :
    ∃ d : Nodes a b, exactOn d f ∧ ∀ i j, exactOn d (gram g i j) := by
  let F := fun u : Option (α × α) => (u.elim f fun p => gram g p.1 p.2)
  have reg : ∀ u, ContinuousOn (F u) (Icc a b) := by
    rintro (_|⟨i,j⟩)
    · exact cf
    exact continuousOn_finsetSum _ (fun k _ => (c k i).mul (c k j))
  obtain ⟨d,hd⟩ := sample hab F reg
  exact ⟨d,hd none,fun i j => hd (some (i,j))⟩

end Gravity.ClockQuadratureTime
