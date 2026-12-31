module
public import Mathlib.Analysis.Calculus.MeanValue

/-! Compact time intervals containing the preparation time. The radius
only enters the constants. Neither endpoint is required to equal its negative. -/
noncomputable section
@[expose] public section
namespace Gravity

structure Slab where
  lo : ℝ
  hi : ℝ
  left : lo ≤ 0
  right : 0 ≤ hi

end Gravity

namespace Gravity.Slab
open Set

abbrev closed (T : Slab) := Icc T.lo T.hi
abbrev core (T : Slab) := Ioo T.lo T.hi
def radius (T : Slab) := max (-T.lo) T.hi
theorem zero (T : Slab) : (0 : ℝ) ∈ T.closed := ⟨T.left,T.right⟩
theorem ordered (T : Slab) : T.lo ≤ T.hi := T.left.trans T.right
theorem nonneg (T : Slab) : 0 ≤ T.radius := T.right.trans (le_max_right _ _)
theorem bound {T : Slab} {s : ℝ} (h : s ∈ T.closed) : |s| ≤ T.radius :=
  abs_le.mpr ⟨(neg_le.mp (le_max_left _ _ : -T.lo ≤ T.radius)).trans h.1,
    h.2.trans (le_max_right _ _)⟩

theorem monotone {A T : Slab} (h : A.closed ⊆ T.closed) : A.radius ≤ T.radius :=
  max_le_max (neg_le_neg (h (left_mem_Icc.mpr A.ordered)).1) (h (right_mem_Icc.mpr A.ordered)).2

def segment (t : ℝ) : Slab :=
  ⟨min 0 t,max 0 t,min_le_left _ _,le_max_left _ _⟩
theorem finish (t : ℝ) : t ∈ (segment t).closed := ⟨min_le_right _ _,le_max_right _ _⟩
theorem between {T : Slab} {t : ℝ} (a : 0 ∈ T.core) (b : t ∈ T.core) :
    (segment t).closed ⊆ T.core :=
  fun _ h => ⟨(lt_min a.1 b.1).trans_le h.1,h.2.trans_lt (max_lt a.2 b.2)⟩

def cut (T : Slab) (r : ℝ) (hr : 0 ≤ r) : Slab :=
  ⟨max T.lo (-r),min T.hi r,max_le T.left (neg_nonpos.mpr hr),le_min T.right hr⟩

theorem mem {T : Slab} {r s : ℝ} {hr : 0 ≤ r} :
    s ∈ (T.cut r hr).closed ↔ s ∈ T.closed ∧ |s| ≤ r := by
  simp only [cut,closed,mem_Icc,max_le_iff,le_min_iff,abs_le]
  tauto

theorem subset (T : Slab) {r : ℝ} (hr : 0 ≤ r) : (T.cut r hr).closed ⊆ T.closed :=
  fun _ h => (mem.mp h).1

theorem extend {T : Slab} {f g : ℝ → ℝ} (p : T.lo < T.hi)
    (cf : ContinuousOn f T.closed) (cg : ContinuousOn g T.closed)
    (h : ∀ t, t ∈ T.core → f t = g t) (t : ℝ) (ht : t ∈ T.closed) : f t = g t :=
  EqOn.of_subset_closure (show EqOn f g T.core from fun _ e => h _ e)
    cf cg Ioo_subset_Icc_self (by rw [core,closure_Ioo p.ne]) ht


theorem segmentRadius (t : ℝ) : (segment t).radius = |t| := by
  unfold radius segment
  dsimp only
  cases le_total 0 t with
  | inl h => rw [min_eq_left h,neg_zero,max_eq_right h,max_eq_right h,abs_of_nonneg h]
  | inr h =>
    have p := neg_nonneg.mpr h
    rw [min_eq_right h,max_eq_left h,max_eq_left p,abs_of_nonpos h]

theorem toPoint {T : Slab} {t : ℝ} (b : t ∈ T.closed) :
    (segment t).closed ⊆ T.closed :=
  fun _ h => ⟨(le_min T.left b.1).trans h.1,h.2.trans (max_le T.right b.2)⟩

end Gravity.Slab
