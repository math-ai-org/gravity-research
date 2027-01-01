module
public import Gravity.ClockRowBracket

/-! The Jacobi identity is needed only along expectation vectors.
It follows there from the row operators even for redundant coordinates. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockLie
open SpinRows SpinWave SpinFourier ClockSymbol SpinSymbol ClockBoson
open Set Filter Topology
open scoped ComplexConjugate ComplexInnerProductSpace
variable {ι τ : Type} [Fintype ι] [Fintype τ] {c : ι → ι → ι → ℝ}

def dir (c : ι → ι → ι → ℝ) (k : ι) : Space ι →L[ℝ] Space ι :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x => direction c (fun i => x i) k
    map_add' := fun x y => PiLp.ext fun i => by
      simp [direction,point,mul_add,Finset.sum_add_distrib]
    map_smul' := fun r x => PiLp.ext fun i => by
      simp [direction,point,Finset.mul_sum,mul_left_comm] }

theorem dirApply (k i : ι) (x : Space ι) :
    dir c k x i = ∑ b, c i k b * x b := rfl

structure Relations (c : ι → ι → ι → ℝ) (x : Space ι) : Prop where
  skew : ∀ i k, dir c k x i = -(dir c i x k)
  jacobi : ∀ j k, dir c j (dir c k x) - dir c k (dir c j x) = ∑ b, c j k b • dir c b x

def comm (n : ℕ) (A B : Op (Row τ)) :=
  (n:ℝ)⁻¹ • Complex.I • (A * B - B * A)

theorem anti (n : ℕ) (A B : Op (Row τ)) : comm n A B = -comm n B A := by
  rw [comm,comm,← smul_neg,← smul_neg,neg_sub]

theorem jacobi (n : ℕ) (A B C : Op (Row τ)) :
    comm n (comm n A B) C - comm n (comm n A C) B = comm n A (comm n B C) := by
  simp only [comm,smul_mul_assoc,mul_smul_comm,← smul_sub]
  congr 4
  noncomm_ring

variable {o : ι → Op (Row τ)}

theorem components (law : LieLaw o 1 c) (n : ℕ) (i k : ι) :
    comm n (o i) (o k) = ∑ b, scaled n c i k b • o b := by
  have e := law i k
  rw [one_smul,smul_mul_assoc,mul_smul_comm,← smul_sub] at e
  simp only [comm,e,Finset.smul_sum,scaled,mul_smul]

theorem left (law : LieLaw o 1 c) (n : ℕ) (i j k : ι) :
    comm n (comm n (o i) (o j)) (o k) =
      ∑ b, scaled n c i j b • comm n (o b) (o k) := by
  rw [components law]
  simp only [comm,Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib,Finset.smul_sum,
    smul_mul_assoc,mul_smul_comm,← smul_sub]
  exact Finset.sum_congr rfl fun _ _ => by rw [smul_comm Complex.I,smul_comm (n:ℝ)⁻¹]

theorem evaluation (law : LieLaw o 1 c) (n : ℕ) (q : Row τ) (k i : ι) :
    dir (scaled n c) k (data o q) i = expect (comm n (o i) (o k)) q := by
  rw [components law,SpinCopy.linearExpect]
  rfl

theorem relations (law : LieLaw o 1 c) (n : ℕ) (q : Row τ) :
    Relations (scaled n c) (data o q) := by
  have e (A : Op (Row τ)) : expect (-A) q = -expect A q := by simp [expect]
  have l (i j k : ι) :
      dir (scaled n c) j (dir (scaled n c) k (data o q)) i =
        expect (comm n (comm n (o i) (o j)) (o k)) q := by
    rw [left law,SpinCopy.linearExpect,dirApply]
    simp only [evaluation law]
  constructor
  · intro i j
    rw [evaluation law,evaluation law,anti,e]
  intro j k
  apply PiLp.ext
  intro i
  change dir _ _ _ i - dir _ _ _ i = EuclideanSpace.proj i _
  rw [map_sum,l,l,← show ∀ A B : Op (Row τ), expect (A-B) q = expect A q - expect B q by
    intros; simp [expect,inner_sub_right], jacobi,anti,left law,e,SpinCopy.linearExpect]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  change _ = scaled n c j k b * (dir (scaled n c) b (data o q) i)
  rw [evaluation law,anti,e,mul_neg,neg_neg]

end Gravity.ClockLie
