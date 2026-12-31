module
public import Gravity.GraphLog

/-! A common heat time for all weights in a compact family. -/
noncomputable section
@[expose] public section
namespace Gravity.GraphHeat
open NormedSpace GraphLog Filter Set
open scoped Matrix.Norms.Operator
open scoped Matrix Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem power (B : Mat ι) (h : ∀ i j, 0 < B i j) (n : ℕ) (i j : ι) :
    0 ≤ (B^n) i j := by
  induction n generalizing j with
  | zero => simp only [pow_zero,Matrix.one_apply]; split <;> norm_num
  | succ n ih =>
    rw [pow_succ,Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (ih k) (h k j).le

theorem positive (A : Mat ι) (h : ∀ i j, i ≠ j → 0 < A i j) (i j : ι) :
    0 < exp A i j := by
  let r := 1 + ∑ k, |A k k|
  let B := A + r • (1 : Mat ι)
  have p (x y : ι) : 0 < B x y := by
    simp only [B,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
    split
    · subst y
      have b := Finset.single_le_sum (s := Finset.univ) (f := fun k => |A k k|)
        (fun k _ => abs_nonneg _) (Finset.mem_univ x)
      dsimp [r]
      linarith [neg_le_abs (A x x)]
    · simpa using h x y (by assumption)
  have t := (entry i j).hasSum (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) B)
  have u := le_hasSum t 1 (fun n _ => by
    change 0 ≤ (n.factorial : ℝ)⁻¹ * (B^n) i j
    exact mul_nonneg (by positivity) (power _ p n i j))
  have v : 0 < exp B i j := lt_of_lt_of_le (by
    simpa only [Nat.factorial_one,Nat.cast_one,inv_one,one_smul,pow_one] using! p i j) u
  have vt : 0 < Real.exp r * exp A i j :=
    v.trans_eq (congrArg (fun M : Mat ι => M i j) (shift A r))
  exact pos_of_mul_pos_right vt (Real.exp_pos r).le

def lap (w : Mat ι) := Matrix.diagonal (fun i => ∑ j, w i j) - w
def gen (ε : ℝ) (w : Mat ι) := (-ε) • lap w
def heat (ε : ℝ) (w : Mat ι) := normalized (gen ε w)
def reading (ε : ℝ) (C : Mat ι) := (-ε⁻¹) • read C
def single (C : Mat ι) (i : ι) := 2 * C i i - ∑ j, C i j

def Window (A : Mat ι) : Prop :=
  0 < (exp A).trace ∧ read (normalized A) = A + offset A • (1 : Mat ι) ∧
  ContDiffAt ℝ 1 read (normalized A) ∧ ∀ i, 0 < single (normalized A) i

section
variable [Nonempty ι]
theorem window : ∀ᶠ A : Mat ι in 𝓝 0, Window A := by
  have n : 0 < size ι := by unfold size; positivity
  have p : 0 < (exp (0:Mat ι)).trace := traceZero.trans_gt n
  have a (i : ι) : 0 < single (normalized (0:Mat ι)) i := by
    rw [single,normalized,traceZero,exp_zero]
    simp [Matrix.one_apply]
    linarith [inv_pos.mpr n]
  have b (i : ι) : Continuous (fun C : Mat ι => single C i) := by
    change Continuous (fun C : Mat ι => 2 * entry i i C - ∑ j, entry i j C)
    fun_prop
  have c : ∀ᶠ A : Mat ι in 𝓝 0, ∀ i, 0 < single (normalized A) i :=
    eventually_all.mpr fun i =>
      ((b i).continuousAt.comp (smoothState p).continuousAt) (lt_mem_nhds (a i))
  filter_upwards [regular,c] with A h ha using ⟨h.1,h.2.1,h.2.2,ha⟩

omit [Nonempty ι] in
theorem linearLap : ∃ L : Mat ι →L[ℝ] Mat ι, ∀ w, L w = lap w := by
  let L : Mat ι →ₗ[ℝ] Mat ι := {
    toFun := lap
    map_add' := by
      intro w v
      ext i j
      simp [lap,Matrix.diagonal_apply,Finset.sum_add_distrib]
      split <;> ring
    map_smul' := by
      intro c w
      ext i j
      simp [lap,Matrix.diagonal_apply,← Finset.mul_sum]
      split <;> ring }
  exact ⟨L.toContinuousLinearMap,fun _ => rfl⟩

theorem common {K : Set (Mat ι)} (h : IsCompact K) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ U : Set (Mat ι), IsOpen U ∧ K ⊆ U ∧ ∀ w ∈ U, Window (gen ε w) := by
  obtain ⟨L,hl⟩ := linearLap (ι := ι)
  let f : ℝ × Mat ι → Mat ι := fun x => (-x.1) • L x.2
  have c : Continuous f := by unfold f; fun_prop
  have a : ({0} : Set ℝ) ×ˢ K ⊆ f ⁻¹' interior {A | Window A} := by
    rintro ⟨t,w⟩ ⟨rfl : t = 0,_⟩
    simpa only [mem_preimage,f,neg_zero,zero_smul] using!
      (mem_interior_iff_mem_nhds.mpr (window (ι := ι)))
  obtain ⟨u,v,hu,hv,hs,ht,hp⟩ := generalized_tube_lemma isCompact_singleton h
    (isOpen_interior.preimage c) a
  have e : ∀ᶠ ε in 𝓝[>] (0:ℝ), ε ∈ u :=
    mem_nhdsWithin_of_mem_nhds (hu.mem_nhds (hs rfl))
  obtain ⟨ε,hε,hεu⟩ := ((eventually_mem_nhdsWithin).and e).exists
  refine ⟨ε,hε,v,hv,ht,fun w hw => ?_⟩
  have z : Window (f (ε,w)) := interior_subset (hp ⟨hεu,hw⟩)
  simpa only [f,hl,gen] using z


end

theorem recovered {ε : ℝ} (p : 0 < ε) {w : Mat ι} (h : Window (gen ε w))
    (i j : ι) (d : i ≠ j) : reading ε (heat ε w) i j = -w i j := by
  rw [reading,heat,h.2.1]
  simp [gen,lap,d]
  field_simp

theorem off {ε : ℝ} (p : 0 < ε) {w : Mat ι} (h : Window (gen ε w))
    (a : ∀ i j, i ≠ j → 0 < w i j) (i j : ι) : 0 < heat ε w i j := by
  apply mul_pos (inv_pos.mpr h.1)
  apply positive
  intro x y d
  simpa [gen,lap,Matrix.diagonal_apply,d] using mul_pos p (a x y d)

theorem symmetry {w : Mat ι} (a : w.IsSymm) (ε : ℝ) : (heat ε w).IsSymm := by
  have b : (gen ε w).IsSymm := by
    change (gen ε w)ᵀ = _
    simp only [gen,lap,Matrix.transpose_smul,Matrix.transpose_sub,
      Matrix.diagonal_transpose,a.eq]
  exact b.exp.smul _

def response (ε : ℝ) (C : Mat ι) (F G : ι → ℝ) (i : ι) :=
  (-1/2 : ℝ) * ∑ j, Information.comm
    (Information.comm (reading ε C) (Matrix.diagonal F)) (Matrix.diagonal G) i j

theorem row {ε : ℝ} (p : 0 < ε) {w : Mat ι} (h : Window (gen ε w))
    (F G : ι → ℝ) (i : ι) :
    response ε (heat ε w) F G i = 1/2 * ∑ j, w i j * (F j-F i) * (G j-G i) :=
  Information.graphForm _ _ (recovered p h) _ _ _


theorem full {A : Mat ι} (h : Window A) : IsUnit (normalized A) := by
  rw [normalized,Algebra.smul_def]
  exact ((isUnit_iff_ne_zero.mpr (inv_ne_zero h.1.ne')).map (algebraMap ℝ (Mat ι))).mul
    (isUnit_exp A)

open scoped ContDiff
theorem smooth {A : Mat ι} {ε : ℝ} (h : Window (gen ε A)) :
    ContDiffAt ℝ ∞ (heat ε) A := by
  obtain ⟨L,hl⟩ := linearLap (ι := ι)
  have a : ContDiffAt ℝ ∞ (gen ε) A := by
    unfold gen
    simp only [← hl]
    fun_prop
  exact (smoothState h.1).comp _ a

end Gravity.GraphHeat
