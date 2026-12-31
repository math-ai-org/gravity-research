module
public import Gravity.SpinCopy
public import Mathlib.Data.Sym.Card

/-! The empirical Hamiltonian preserves permutation symmetry of all
rows. Counting multisets bounds the dimension available to the logical
measurement in Appendix C. -/
noncomputable section
@[expose] public section
namespace Gravity.SpinSymmetry
open SpinWave SpinRows SpinFourier MeasureTheory Module

variable {σ ι : Type} [Fintype σ] {N : ℕ}

def permute (p : Equiv.Perm (Fin N)) : Op (Many σ N) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun v => WithLp.toLp 2 fun w => v (w ∘ p)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

def sector (σ : Type) [Fintype σ] (N : ℕ) : Submodule ℂ (Many σ N) where
  carrier := {v | ∀ p : Equiv.Perm (Fin N), permute p v = v}
  zero_mem' := fun _ => map_zero _
  add_mem' := by
    intro x y hx hy p
    rw [map_add,hx p,hy p]
  smul_mem' := by
    intro c x hx p
    rw [map_smul,hx p]

theorem preparation (q : Row σ) (N : ℕ) : power q N ∈ sector σ N := by
  intro p
  exact PiLp.ext fun w => Equiv.prod_comp p (fun i => q (w i))

theorem sitePerm (p : Equiv.Perm (Fin N)) (i : Fin N) (A : Op (Row σ)) :
    permute p * site i A = site (p i) A * permute p := by
  apply ContinuousLinearMap.ext
  intro v
  refine PiLp.ext fun w => ?_
  change A (slice i v (w ∘ p)) (w (p i)) = A (slice (p i) (permute p v) w) (w (p i))
  have e : slice i v (w ∘ p) = slice (p i) (permute p v) w := by
    refine PiLp.ext fun b => ?_
    change v (Function.update (w ∘ p) i b) = v (Function.update w (p i) b ∘ p)
    rw [Function.update_comp_equiv,p.symm_apply_apply]
  rw [e]

theorem empirical (p : Equiv.Perm (Fin N)) (o : ι → Op (Row σ)) (a : ι) :
    Commute (permute p) (average o N a) := by
  apply Commute.smul_right
  change _ * (∑ i, site i (o a)) = (∑ i, site i (o a)) * permute p
  rw [Finset.mul_sum,Finset.sum_mul]
  simp_rw [sitePerm]
  exact Equiv.sum_comp p (fun i => site i (o a) * permute p)

variable [Nonempty σ] [Fintype ι] {o : ι → Op (Row σ)}

theorem quantized (ho : ∀ a, IsSelfAdjoint (o a)) (p : Equiv.Perm (Fin N)) (f : Test ι) :
    Commute (permute p) (quantize (average o N) f) := by
  have h := SpinFourier.finite (SpinRows.hermitian ho N) f
  unfold Commute SemiconjBy quantize
  rw [← integral_const_mul_of_integrable h,← integral_mul_const_of_integrable h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  exact Commute.smul_right (Commute.exp_right (Commute.sum_right _ _ _ fun a _ =>
    ((empirical p o a).smul_right _).smul_right _)) _

theorem evolved (ho : ∀ a, IsSelfAdjoint (o a)) (n J : ℕ) (f : Test ι)
    (q : Row σ) (t : ℝ) : SpinCopy.state o n J f q t ∈ sector σ (n*J) := by
  intro p
  have h : Commute (permute p) (flow (generator (average o (n*J)) f J) t) :=
    (((((quantized ho p f).smul_right (J : ℝ)).smul_right Complex.I).neg_right).smul_right t).exp_right
  exact (DFunLike.congr_fun h.eq (power q (n*J))).trans
    (congrArg (flow _ t) (preparation q (n*J) p))

omit [Fintype σ] in
def counts (w : Fin N → σ) : Sym σ N :=
  ⟨Finset.univ.val.map w,by simp⟩

omit [Fintype σ] [Nonempty σ] in
theorem related {w v : Fin N → σ} (eq : counts w = counts v) :
    ∃ p : Equiv.Perm (Fin N), v ∘ p = w := by
  classical
  have h (a : σ) : Fintype.card {i // w i = a} = Fintype.card {i // v i = a} := by
    have e := congrArg (fun s : Sym σ N => Multiset.count a s.val) eq
    simp only [counts,Multiset.count_map,← Finset.filter_val,← Finset.card_def] at e
    simpa only [Fintype.card_subtype,eq_comm] using e
  let E := fun a => Fintype.equivOfCardEq (h a)
  exact ⟨Equiv.ofFiberEquiv E,funext (Equiv.ofFiberEquiv_map E)⟩

omit [Nonempty σ] in
theorem dimension (N : ℕ) : finrank ℂ (sector σ N) ≤ (Fintype.card σ).multichoose N := by
  classical
  let R : (Sym σ N → ℂ) →ₗ[ℂ] Many σ N := {
    toFun f := WithLp.toLp 2 fun w => f (counts w)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  have sub : sector σ N ≤ LinearMap.range R := by
    intro x hx
    let f := fun s : Sym σ N =>
      if h : ∃ w, counts w = s then x h.choose else 0
    refine ⟨f,PiLp.ext fun w => ?_⟩
    change f (counts w) = x w
    have h : ∃ v, counts v = counts w := ⟨w,rfl⟩
    rw [show f (counts w) = x h.choose by simp [f,h]]
    obtain ⟨p,hp⟩ := related h.choose_spec
    rw [← hp]
    exact congrArg (fun y : Many σ N => y w) (hx p)
  rw [← Sym.card_sym_eq_multichoose σ N,← Module.finrank_pi ℂ]
  exact (Submodule.finrank_mono sub).trans (LinearMap.finrank_range_le R)


theorem ratio {d n : ℕ} (hd : 2 ≤ d) :
    (n+1) * d.multichoose (n+1) = (d+n) * d.multichoose n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hd
  rw [Nat.multichoose_eq,Nat.multichoose_eq,
    show 2+k+(n+1)-1 = (k+n+1)+1 by omega,show 2+k+n-1 = k+n+1 by omega,
    mul_comm,← Nat.add_one_mul_choose_eq]
  ring_nf

theorem step {d n i : ℕ} (hd : 2 ≤ d) (hi : i ≤ n) :
    (i+1) * d.multichoose (n+1) ≤ (d+i) * d.multichoose n := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos n)
  rw [mul_left_comm,ratio hd,← mul_assoc,← mul_assoc]
  apply Nat.mul_le_mul_right
  nlinarith

theorem triple {d : ℕ} (hd : 2 ≤ d) (n : ℕ) :
    2 * d.multichoose (n+3) ≤ d^3 * d.multichoose n := by
  have a : d.multichoose (n+1) ≤ d * d.multichoose n := by
    simpa using step hd (Nat.zero_le n)
  have b := (step hd (show 1 ≤ n+1 by omega)).trans (Nat.mul_le_mul_left _ a)
  have c := step hd (show 2 ≤ n+2 by omega)
  have e : (d+2)*(d+1)*d ≤ 3*d^3 := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hd
    ring_nf
    omega
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 3 by decide)
  linarith only [Nat.mul_le_mul_left (d+2) b,c,Nat.mul_le_mul_right (d.multichoose n) e]

theorem copies {d : ℕ} (hd : 2 ≤ d) (N b : ℕ) (h : 3*b ≤ N) :
    2^b * d.multichoose N ≤ d^N := by
  induction b generalizing N with
  | zero =>
    rw [pow_zero,one_mul]
    induction N with
    | zero => simp
    | succ n ih =>
      have e : d.multichoose (n+1) ≤ d * d.multichoose n := by
        simpa using step hd (Nat.zero_le n)
      rw [pow_succ',← Nat.succ_eq_add_one]
      exact e.trans (Nat.mul_le_mul_left _ (ih (by simp)))
  | succ b ih =>
    obtain ⟨n,rfl⟩ : ∃ n, N = n+3 := ⟨N-3,by omega⟩
    rw [pow_succ, mul_assoc,pow_add]
    refine (Nat.mul_le_mul_left _ (triple hd n)).trans ?_
    rw [mul_left_comm,mul_comm (d^n)]
    exact Nat.mul_le_mul_left _ (ih n (by omega))

omit [Nonempty σ] in
theorem capacity (d : 2 ≤ Fintype.card σ) (b : ℕ) (h : 3*b ≤ N) :
    2^b * finrank ℂ (sector σ N) ≤ finrank ℂ (Many σ N) := by
  rw [finrank_euclideanSpace,Fintype.card_fun,Fintype.card_fin]
  exact (Nat.mul_le_mul_left _ (dimension N)).trans (copies d N b h)

end Gravity.SpinSymmetry
